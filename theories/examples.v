(*
  Worked examples: a small CFG-Yul program, its execution with the
  small-step semantics, and the liveness and constancy checkers
  accepting correct analysis results and rejecting wrong ones.

  Every [Example] is proved by computation, so this file is also a
  regression test: it stops compiling if the semantics or a checker
  changes its behaviour on these programs.

  The program corresponds to the following Yul code:

      function f(x) -> r {
          r := mul(x, 2)
      }
      let a := add(0x0200, 0x02)
      let b := f(a)
      let k
      switch lt(b, 0x1000)
      case 0 { k := 2 }
      default { k := 1 }
      sstore(k, b)

  In CFG form, the [switch] becomes a conditional jump, and [k] is
  defined by a phi function in the block where both branches meet:

      function f(v0):
        Block0:  v1 := mul(v0, 0x2)
                 return v1

      function main():
        Block0:  v0 := add(0x0200, 0x02)
                 v1 := f(v0)
                 v2 := lt(v1, 0x1000)
                 if v2 then Block1 else Block2
        Block1:  jump Block3
        Block2:  jump Block3
        Block3:  v3 := phi(Block1: 0x1, Block2: 0x2)
                 sstore(v3, v1)
                 terminate

  Since f(0x0202) = 0x0404 < 0x1000, execution goes through Block1,
  so the program stores 0x0404 at address 0x1.

  The same program, compiled by solc, is in benchmark/example/, where
  it serves as the input of the examples in the READMEs. solc's CFG
  has the same shape, with different variable and block numbers, and
  it tests the switch with an extra [eq(lt(...), 0)].
*)

Require Import FORYU.checker.
Require Import FORYU.constancy_info.
From Stdlib Require Import List String ZArith.
Import ListNotations.
Open Scope string_scope.
Open Scope N_scope.

Import Checker.

(* ** The program **

The liveness and constancy checkers are built from separate
instances of the program datatype (see checker.v), which Rocq does
not identify. The program is therefore defined once, in a functor over
the program datatype, and instantiated for each checker below. *)

Module Type EVM_CFG_PROG.
  Include CFGProg(EVMDialectBC).
End EVM_CFG_PROG.

Module ExampleProgram (P: EVM_CFG_PROG).
  Module I := P.InstrD.
  Module B := P.BlockD.

  Definition lit (z: Z) : P.InstrD.SimpleExprD.t := inr (U256.to_t z).
  Definition var (v: VarID.t) : P.InstrD.SimpleExprD.t := inl v.

  (* function f(v0) *)
  Definition f_block0 : B.t :=
    B.construct 0 [] B.PhiInfoD.empty (B.ExitInfoD.ReturnBlock [inl 1%N])
      [ I.construct [var 0; lit 2] [1%N] (inl (inr EVM_opcode.MUL)) ].

  Definition f : P.CFGFunD.t := P.CFGFunD.construct "f" [0%N] [f_block0] 0.

  (* function main() *)
  Definition main_block0 : B.t :=
    B.construct 0 [] B.PhiInfoD.empty (B.ExitInfoD.ConditionalJump (inl 2%N) 1 2)
      [ I.construct [lit 0x0200; lit 0x02] [0%N] (inl (inr EVM_opcode.ADD));
        I.construct [var 0] [1%N] (inl (inl "f"));
        I.construct [var 1; lit 0x1000] [2%N] (inl (inr EVM_opcode.LT)) ].

  Definition main_block1 : B.t :=
    B.construct 1 [] B.PhiInfoD.empty (B.ExitInfoD.Jump 3) [].

  Definition main_block2 : B.t :=
    B.construct 2 [] B.PhiInfoD.empty (B.ExitInfoD.Jump 3) [].

  (* v3 := phi(Block1: 0x1, Block2: 0x2) *)
  Definition main_block3_phi : B.PhiInfoD.t :=
    fun pred =>
      match pred with
      | 1%N => B.PhiInfoD.construct [lit 1]
      | 2%N => B.PhiInfoD.construct [lit 2]
      | _ => B.PhiInfoD.empty_in_phi_info
      end.

  Definition main_block3 : B.t :=
    B.construct 3 [3%N] main_block3_phi B.ExitInfoD.Terminate
      [ I.construct [var 3; var 1] [] (inl (inr EVM_opcode.SSTORE)) ].

  Definition main : P.CFGFunD.t :=
    P.CFGFunD.construct "main" [] [main_block0; main_block1; main_block2; main_block3] 0.

  Definition prog : P.t := P.construct "example" "main" [f; main].
End ExampleProgram.

(* The instance used by the semantics and the liveness checker *)
Module Prog := ExampleProgram(EVMCFGProg).
(* The instance used by the constancy checker *)
Module ProgC := ExampleProgram(EVMConstancy.SmallStepD.CFGProgD).


(* ** Execution ** *)

(* The initial state: [main] about to execute its entry block, with
empty storage and memory *)
Definition initial_state : EVMState.t :=
  {| EVMState.call_stack :=
       [ {| EVMSmallStep.StackFrameD.fname := "main";
            EVMSmallStep.StackFrameD.locals := EVMSmallStep.LocalsD.empty;
            EVMSmallStep.StackFrameD.curr_bid := 0;
            EVMSmallStep.StackFrameD.pc := 0 |} ];
     EVMState.status := Status.Running;
     EVMState.dialect_state := FORYU.evm_dialect.EVMState.empty |}.

(* Executes steps until the program stops, or [fuel] steps *)
Fixpoint run (fuel: nat) (s: EVMState.t) : EVMState.t :=
  match fuel with
  | O => s
  | S n =>
      match EVMSmallStep.step s Prog.prog with
      | None => s
      | Some s' => run n s'
      end
  end.

Definition final_state : EVMState.t := run 100 initial_state.

Definition stored_at (s: EVMState.t) (addr: Z) : Z :=
  U256.val (FORYU.evm_dialect.EVMState.storage s.(EVMState.dialect_state) (U256.to_t addr)).

(* The program terminates normally... *)
Example exec_terminates : final_state.(EVMState.status) = Status.Terminated.
Proof. vm_compute. reflexivity. Qed.

(* ... after 9 steps: 3 instructions in main's Block0 with a call to
f in between (its instruction and its return), the conditional jump,
the jump in Block1, and Block3's instruction and termination *)
Example exec_steps :
  exists s, EVMSmallStep.eval 9 initial_state Prog.prog = Some s /\
            s.(EVMState.status) = Status.Terminated.
Proof. eexists. vm_compute. split; reflexivity. Qed.

(* ... having stored f(0x0202) = 0x0404 at address 0x1 *)
Example exec_storage : stored_at final_state 0x1 = 0x0404%Z.
Proof. vm_compute. reflexivity. Qed.

Example exec_storage_other : stored_at final_state 0x2 = 0%Z.
Proof. vm_compute. reflexivity. Qed.


(* ** Liveness **

The liveness information gives the live-in and live-out sets of
every block. The live-in set of a block is taken right after its phi
function: v3 is live at the entry of Block3, and it is not live at the
exit of Block1 and Block2, which only need v1. *)

Definition set := EVMLiveness.list_to_set.

(* The exact solution of the liveness equations *)
Definition live_info : EVMLiveness.prog_live_info_t :=
  fun fname =>
    match fname with
    | "f" => Some (fun bid =>
        match bid with
        | 0%N => Some (set [0%N], set [1%N])
        | _ => None
        end)
    | "main" => Some (fun bid =>
        match bid with
        | 0%N => Some (set [], set [1%N])
        | 1%N => Some (set [1%N], set [1%N])
        | 2%N => Some (set [1%N], set [1%N])
        | 3%N => Some (set [1%N; 3%N], set [])
        | _ => None
        end)
    | _ => None
    end.

(* [check_program] requires the exact solution ([--liveness optimal]);
[check_program_subset] accepts any sound over-approximation
([--liveness subset]). Both accept the exact solution. *)
Example live_exact_optimal : EVMLiveness.check_program Prog.prog live_info = true.
Proof. vm_compute. reflexivity. Qed.

Example live_exact_subset : EVMLiveness.check_program_subset Prog.prog live_info = true.
Proof. vm_compute. reflexivity. Qed.

(* An over-approximation: v1 claimed live at the exit of Block3,
although the program terminates there. It is sound, but not exact. *)
Definition live_info_over : EVMLiveness.prog_live_info_t :=
  fun fname =>
    match fname with
    | "main" => Some (fun bid =>
        match bid with
        | 3%N => Some (set [1%N; 3%N], set [1%N])
        | _ => (match live_info "main" with Some fi => fi bid | None => None end)
        end)
    | _ => live_info fname
    end.

Example live_over_optimal : EVMLiveness.check_program Prog.prog live_info_over = false.
Proof. vm_compute. reflexivity. Qed.

Example live_over_subset : EVMLiveness.check_program_subset Prog.prog live_info_over = true.
Proof. vm_compute. reflexivity. Qed.

(* A wrong result: v1 missing from the live-in set of Block3, although
the [sstore] there reads it. Both checkers reject it. *)
Definition live_info_wrong : EVMLiveness.prog_live_info_t :=
  fun fname =>
    match fname with
    | "main" => Some (fun bid =>
        match bid with
        | 3%N => Some (set [3%N], set [])
        | _ => (match live_info "main" with Some fi => fi bid | None => None end)
        end)
    | _ => live_info fname
    end.

Example live_wrong_optimal : EVMLiveness.check_program Prog.prog live_info_wrong = false.
Proof. vm_compute. reflexivity. Qed.

Example live_wrong_subset : EVMLiveness.check_program_subset Prog.prog live_info_wrong = false.
Proof. vm_compute. reflexivity. Qed.


(* ** Constancy **

The constancy information gives, for every program point of every
block, the variables known to hold a constant value. A block with n
instructions has n+1 program points: before each instruction, and at
the exit. *)

Definition no_consts : EVMConstancy.pp_const_info_t := VarMap.empty _.
Definition consts (l: list (VarID.t * Z)) : EVMConstancy.pp_const_info_t :=
  List.fold_left (fun m p => VarMap.add (fst p) (U256.to_t (snd p)) m) l no_consts.

(* v0 is constant (0x0202, computed by [add] from constants) from its
definition on. Nothing is known about v1, the result of a call (the
analysis is intra-procedural), nor about v2, which depends on v1.
Neither is v3: it is 0x1 or 0x2 depending on the predecessor of
Block3. *)
Definition const_info : EVMConstancy.prog_const_info_t :=
  fun fname =>
    match fname with
    | "f" => Some (fun bid =>
        match bid with
        | 0%N => Some [no_consts; no_consts]
        | _ => None
        end)
    | "main" => Some (fun bid =>
        match bid with
        | 0%N => Some [no_consts; consts [(0%N, 0x0202%Z)];
                       consts [(0%N, 0x0202%Z)]; consts [(0%N, 0x0202%Z)]]
        | 1%N => Some [consts [(0%N, 0x0202%Z)]]
        | 2%N => Some [consts [(0%N, 0x0202%Z)]]
        | 3%N => Some [consts [(0%N, 0x0202%Z)]; consts [(0%N, 0x0202%Z)]]
        | _ => None
        end)
    | _ => None
    end.

Example const_valid : EVMConstancy.check_const_program ProgC.prog const_info = true.
Proof. vm_compute. reflexivity. Qed.

(* Claiming fewer constants is always valid: here, none at all *)
Definition const_info_none : EVMConstancy.prog_const_info_t :=
  fun fname =>
    match fname with
    | "f" => Some (fun bid =>
        match bid with
        | 0%N => Some [no_consts; no_consts]
        | _ => None
        end)
    | "main" => Some (fun bid =>
        match bid with
        | 0%N => Some [no_consts; no_consts; no_consts; no_consts]
        | 1%N | 2%N => Some [no_consts]
        | 3%N => Some [no_consts; no_consts]
        | _ => None
        end)
    | _ => None
    end.

Example const_none_valid : EVMConstancy.check_const_program ProgC.prog const_info_none = true.
Proof. vm_compute. reflexivity. Qed.

(* A wrong result: v3 claimed to be 0x1 at the entry of Block3. It
holds when coming from Block1, but not from Block2. *)
Definition const_info_wrong : EVMConstancy.prog_const_info_t :=
  fun fname =>
    match fname with
    | "main" => Some (fun bid =>
        match bid with
        | 3%N => Some [consts [(0%N, 0x0202%Z); (3%N, 0x1%Z)]; consts [(0%N, 0x0202%Z)]]
        | _ => (match const_info "main" with Some fi => fi bid | None => None end)
        end)
    | _ => const_info fname
    end.

Example const_wrong : EVMConstancy.check_const_program ProgC.prog const_info_wrong = false.
Proof. vm_compute. reflexivity. Qed.
