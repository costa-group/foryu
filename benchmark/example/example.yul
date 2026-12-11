object "Example" {
    code {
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
    }
}
