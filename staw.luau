-- staw.luau, 22/11/2026
local caw = require("./caw")
local awn = require("./awn")

local tests: { { read name: string, read run: () -> () } } = {}
local checks = 0

local function test(name: string, fn: () -> ())
    table.insert(tests, { name = name, run = fn })
end

local function expect<T>(value: T)
    local t = {}

    function t.toBe(other: T, level: number?)
        checks += 1

        if value ~= other then
            error(`FAILTEST: "{ value }" ({ typeof(value) }) was not "{ other }" ({ typeof(other) }).`, level or 2)
        end
    end

    return t
end

type CheckResult = {
    read source: string,
    read errors: { read caw.Diagnostic? },
    read localTypeEnv: { read [string]: awn.Type? },
    read localTypeAssociations: { read [string]: awn.Type? },
}

local function check(source): CheckResult
    local errors: { caw.Diagnostic } = {}

    local parse = caw.parse(source)
    -- TODO luau cast.
    table.move(parse.errors :: any, 1, #parse.errors, 1, errors)

    local solverResult = awn.run(source, parse.root, { LogInference = false })
    table.move(solverResult.typeErrors :: any, 1, #solverResult.typeErrors, #errors + 1, errors)

    return {
        source = source,
        errors = errors,
        localTypeEnv = solverResult.localTypeEnv,
        localTypeAssociations = solverResult.localTypeAssociations,
    }
end

local function requireNoErrors(result: CheckResult)
    checks += 1

    if #result.errors > 0 then
        local str = `FAILTEST: Got { #result.errors } error(s):\n`
        caw.logErrors(result.source, result.errors, function(s)
            str ..= s .. "\n"
        end)

        error(str, 2)
    end

    return result
end

local function requireError(result: CheckResult, err: string?)
    checks += 1

    if #result.errors ~= 1 then
        if #result.errors == 0 then
            error(`FAILTEST: Expected 1 error, but got none.`, 2)
        else
            local str = `FAILTEST: Expected only 1 error, but got { #result.errors }:\n`
            caw.logErrors(result.source, result.errors, function(s)
                str ..= s .. "\n"
            end)

            error(str, 2)
        end
    end

    if err then
        local got = assert(result.errors[1])
        expect(got.message).toBe(err, 3)
    end

    return result
end

local function expectType(result: CheckResult, name: string)
    local var = result.localTypeAssociations[name]

    if not var then
        error(`FAILTEST: '{ name }' was not defined.`)
    end

    return expect(awn.typeToString(awn.simplify(var)))
end

local function expectError(result: CheckResult, index: number)
    if #result.errors < index then
        error(`FAILTEST: Too few errors, needed at least { index }, got only { #result.errors }.`, 2)
    end

    checks += 1
    return expect(assert(result.errors[index]).message)
end

test("infer() Declaration Constant", function()
    requireNoErrors(check("let x = 5"))
end)

test("infer() Declaration Singleton", function()
    requireNoErrors(check("let x = \"hello\""))
end)

test("infer() Declaration annotated", function()
    requireNoErrors(check("let x: number = 1"))
end)

test("infer() Reference", function()
    requireNoErrors(check("print"))
end)

test("error infer() Reference", function()
    requireError(check("nonexistent"), "Invalid reference 'nonexistent'.")
end)

test("infer() List empty", function()
    expectType(requireNoErrors(check("let x = {}")), "x")
        .toBe("{ unknown }")
end)

test("infer() List with items", function()
    expectType(requireNoErrors(check("let x = { 1, true }")), "x")
        .toBe("{ true | number }")
end)

test("infer() ReadIndex", function()
    expectType(requireNoErrors(check("let x = {} let y = x[1]")), "y")
        .toBe("unknown")
end)

test("error infer() ReadIndex bounds", function()
    requireError(
        check("let x = { true } let y: number = x[1]"),
        "Type error: Expected this to be 'number', but got 'true': Unexpected `true`."
    )
end)

test("infer() WriteIndex", function()
    expectType(requireNoErrors(check("let x = {} x[1] = true")), "x")
        .toBe("{ true }")
end)

test("infer() UnaryOperation '-'", function()
    requireNoErrors(check("-1"))
end)

test("infer() UnaryOperation '#'", function()
    requireNoErrors(check("#{}"))
end)

test("infer() BinaryOperation '='", function()
    requireNoErrors(check("let x = 1 x = 2"))
end)

test("error infer() BinaryOperation '=' undefined", function()
    requireError(check("x = 2"), "Undefined variable 'x'.")
end)

test("error infer() BinaryOperation '=' builtins", function()
    requireError(check("print = 2"), "Cannot re-assign builtins.")
end)

test("infer() BinaryOperation '=' function parameter non-free", function()
    expectType(requireNoErrors(check("function f(x: number) x = 1 end")), "f").toBe("number -> number")
end)

test("infer() BinaryOperation '=' annotated", function()
    requireNoErrors(check("let x: number = 1 x = 2"))
end)

test("infer() BinaryOperation arithmetic", function()
    requireNoErrors(check([[
        let x = 1
        x + 1
        x - 1
        x * 1
        x / 1
        x // 1
    ]]))
end)

test("infer() BinaryOperation ..", function()
    expectType(requireNoErrors(check("let x = \"a\" .. \"b\"")), "x").toBe("string")
end)

test("infer() BinaryOperation numeric logical", function()
    requireNoErrors(check([[
        let x = 1
        x < 1
        x <= 1
        x > 1
        x >= 1
    ]]))
end)

test("infer() BinaryOperation logical equality", function()
    requireNoErrors(check("1 == 2 ~= 3"))
end)

test("error infer() BinaryOperation '#'", function()
    requireError(check("1 # 2"))
end)

test("infer() Function explicit generics", function()
    requireNoErrors(check("function f<T>(x: T): T return x end"))
end)

test("infer() Function unit return type", function()
    expectType(requireNoErrors(check("function f(): () end")), "f").toBe("() -> ()")
end)

test("infer() Function expected return", function()
    requireNoErrors(check("let f: () -> number = function() return 5 end"))
end)

test("infer() Function variadic", function()
    expectType(requireNoErrors(check("function f(...) end")), "f").toBe("(...unknown) -> ()")
end)

test("infer() Return inferred first", function()
    expectType(requireNoErrors(check("function f() return 5 end")), "f").toBe("() -> number")
end)

test("error infer() Return no value got return", function()
    requireError(check("function f(): () return 1 end"))
end)

test("error infer() Return outside function", function()
    requireError(check("return"))
end)

test("error infer() Call unknown", function()
    requireError(check("foo()"))
end)

test("error infer() Call erroenous implicit generic instantiation", function()
    requireError(check("function id(x) return x end let y: string = id(1)"))
end)

test("error infer() Call not callable", function()
    requireError(check("let x = 1 x()"))
end)

test("infer() Call simple overload resolution", function()
    expectType(requireNoErrors(check([[
        let f: (number -> boolean) & (string -> number) = valuenever
        let x = f(1)
    ]])), "x").toBe("boolean")
end)

test("error infer() Call simple overload resolution arity mismatch", function()
    expectType(requireError(check([[
        let f: ((number) -> boolean) & ((string) -> number) = valuenever
        let x = f(1, 2)
    ]])), "x").toBe("unknown") -- TODO: This should really be `*error*`.
end)

test("error infer() Call simple overload resolution type mismatch", function()
    expectType(requireError(check([[
        let f: ((number) -> boolean) & ((string) -> number) = valuenever
        let x = f(nil)
    ]])), "x").toBe("unknown") -- TODO: This should really be `*error*`.
end)

test("infer() Call normalized overload resolution", function()
    expectType(requireNoErrors(check([[
        let f: (true -> number) & (false -> nil) = valuenever
        let x: boolean = true
        let y = f(x)
    ]])), "y").toBe("nil | number")
end)

test("infer() Call overlapping", function()
    expectType(requireNoErrors(check([[
        let f: (number -> string) & ((string | number) -> boolean) = valuenever
        let x = f(1)
    ]])), "x").toBe("boolean | string")
end)

test("error infer() Call overlapping leftover", function()
    requireError(check([[
        let f: (true -> string) & (false -> number) = valuenever
        let x: boolean | nil = true
        let y = f(x)
    ]]))
end)

test("infer() IfCondition", function()
    expectType(requireNoErrors(check([[
        let x = if 1 then
            true
        else
            nil
        end
    ]])), "x").toBe("nil | true")
end)

test("infer() VariadicArguments", function()
    expectType(requireNoErrors(check([[
        function f(...)
            let x = ...
            return x
        end
    ]])), "f").toBe("<T, U>(...(T & U) | U) -> T | U")
end)

test("error parse VariadicArguments not variadic", function()
    expectType(requireError(check([[
        function f()
            let x = ...
            return x
        end
    ]])), "f").toBe("() -> *error*")
end)

test("infer() VariadicSelection", function()
    expectType(requireNoErrors(check([[
        function f(x, ...)
            return ...[x]
        end
    ]])), "f").toBe("<T>(number, ...T) -> T")
end)

test("error parse VariadicSelection not variadic", function()
    expectType(requireError(check([[
        function f()
            return ...[1]
        end
    ]])), "f").toBe("() -> *error*")
end)

test("infer() VariadicLength", function()
    expectType(requireNoErrors(check([[
        function f(...)
            return #...
        end
    ]])), "f").toBe("(...unknown) -> number")
end)

test("error infer() VariadicLength", function()
    expectType(requireError(check([[
        function f()
            return #...
        end
    ]])), "f").toBe("() -> number")
end)

test("infer() TypeAliasDeclaration", function()
    requireNoErrors(check([[
        type x = number
    ]]))
end)

test("error infer() TypeAliasDeclaration redefinition", function()
    requireError(check([[
        type string = number
    ]]))
end)

test("infer() TypeAliasDeclaration generic", function()
    requireNoErrors(check([[
        type test<T> = { T }
    ]]))
end)

test("error check()", function()
    requireError(check([[
        let x: number = true
    ]]))
end)

test("reduceTypeFunctions()", function()
    expectType(requireNoErrors(check([[
        let x: items<{ number }> = 5
    ]])), "x").toBe("number")
end)

test("reduceTypeFunctions() stuck", function()
    expectType(requireNoErrors(check([[
        type test<T> = items<T> | nil
        let x: test<{ number }> = 1
    ]])), "x").toBe("nil | number")
end)

test("error reduceTypeFunctions() failed", function()
    expectType(requireError(check([[
        let x: items<nil> = valuenever
    ]])), "x").toBe("*error*")
end)

test("error reduceTypeFunctions() type alias wrong number of generic arguments", function()
    requireError(check([[
        type test<T> = { T }
        let x: test<true, false> = 1
    ]]))
end)

test("error reduceTypeFunctions() does not accept type arguments", function()
    requireError(check([[
        let x: number<true> = 1
    ]]))
end)

test("error reduceTypeFunctions() invalid type function", function()
    requireError(check([[
        let x: foo<true> = 1
    ]]))
end)

test("reduceTypeFunctions() negation", function()
    expectType(requireNoErrors(check([[
        let x: ~items<{ number }> = nil
    ]])), "x").toBe("~number")
end)

test("issubtypeof_TypeFunction()", function()
    expectType(requireNoErrors(check([[
        let x: issubtypeof<number, number | nil> = true
    ]])), "x").toBe("true")
end)

test("error issubtypeof_TypeFunction()", function()
    requireError(check([[
        let x: issubtypeof<number> = true
    ]]))
end)

test("items_TypeFunction()", function()
    expectType(requireNoErrors(check([[
        let x: items<{ number }> = 1
    ]])), "x").toBe("number")
end)

test("error items_TypeFunction()", function()
    requireError(check([[
        let x: items<nil> = 1
    ]]))
end)

test("error items_TypeFunction() wrong number of arguments", function()
    requireError(check([[
        let x: items<nil, true> = 1
    ]]))
end)

test("simplify_TypeFunction()", function()
    expectType(requireNoErrors(check([[
        let x: simplify<(number | nil) & (string | nil)> = nil
    ]])), "x").toBe("nil")
end)

test("error simplify_TypeFunction()", function()
    requireError(check([[
        let x: simplify<> = nil
    ]]))
end)

test("instantiateGenericsAtCallsite() applyBounds == false", function()
    requireNoErrors(check([[
        let x: (number) -> number = function<T>(x: T): T
            return x
        end
    ]]))
end)

test("typeAnnotationToType() Function generics", function()
    requireNoErrors(check([[
        let x: <T>(T) -> T = function<U>(y: U): U
            return y
        end
    ]]))
end)

test("error typeAnnotationToType() Reference unknown type", function()
    requireError(check([[
        type hello = hi
    ]]))
end)

test("error typeAnnotationToType() Reference requires type arguments", function()
    requireError(check([[
        type test<T> = { T }
        type test2 = test
    ]]))
end)

test("typeAnnotationToType() Unit", function()
    requireNoErrors(check([[
        type test = ()
    ]]))
end)

test("incomplete type alias instantiation", function()
    local result = check("type test = hi<a")
    expect(#result.errors).toBe(3)
    expectError(result, 1).toBe("Expected '>', but reached end-of-file.")
    expectError(result, 2).toBe("Unknown type 'a'.")
    expectError(result, 3).toBe("Invalid type function 'hi'.")
end)

test("recursive parameter bounds", function()
    expectType(requireNoErrors(check("function f(x, y) x = y y = x end")), "f")
        .toBe("<T>(T, T) -> T")
end)

test("typeToString() negated", function()
    expectType(requireNoErrors(check("let x: simplify<~nil> = 1")), "x").toBe("~nil")
end)

test("error isExactly() r1", function()
    requireError(check("let x: { number | nil } = valuenever let y: { number } = x"))
end)

test("error isExactly() r2", function()
    requireError(check("let x: { number } = valuenever let y: { number | nil } = x"))
end)

test("error isSubtypeOf() pending no equivalent", function()
    requireError(check([[
        function f<T>(x: T)
            let y: items<T> = valuenever
            let z: string = y
        end
    ]]))
end)

test("error isSubtypeOf() functions", function()
    requireError(check([[
        let x: number = print
    ]]))
end)

test("error isSubtypeOf() lists", function()
    requireError(check([[
        let x: number = {}
    ]]))
end)

test("error isSubtypeOf() strings singletons missing negation", function()
    requireError(check([[
        let x: ~"hi" = nil
        let y: ~"hi" & ~"hello" = x
    ]]))
end)

test("error isSubtypeOf() strings singletons unexpected noncofinite", function()
    requireError(check([[
        let x: "hi" | "hello" = "bye"
    ]]))
end)

test("error isSubtypeOf() strings singletons excluded", function()
    requireError(check([[
        let x: ~"hi" = "hi"
    ]]))
end)

test("error isFunctionSubtypeOf() would have to be", function()
    requireError(check([[
        let x: (number) -> string = function<T>(y: T): T
            return y
        end
    ]]))
end)

test("union() functions", function()
    expectType(requireNoErrors(check([[
        let x: simplify<(boolean -> string) | (true -> string)> = valuenever
    ]])), "x").toBe("true -> string")
end)

test("union() functions mirrored", function()
    expectType(requireNoErrors(check([[
        let x: simplify<(true -> string) | (boolean -> string)> = valuenever
    ]])), "x").toBe("true -> string")
end)

test("union() functions unrelated", function()
    expectType(requireNoErrors(check([[
        let x: simplify<(true -> string) | (nil -> string)> = valuenever
    ]])), "x").toBe("(true -> string) | (nil -> string)")
end)

test("error negate() generic", function()
    requireError(check("function f<T>(x: T): ~T return valuenever end"))
end)

test("error negate() function", function()
    requireError(check("let x: ~() -> () = valuenever"))
end)

test("error negate() list", function()
    requireError(check("let x: ~{ nil } = valuenever"))
end)

test("id", function()
    local result = requireNoErrors(check([[
        function id(x)
            return x
        end

        let y = id(5)
    ]]))

    expectType(result, "id")
        .toBe("<T>(T) -> T")
    expectType(result, "y")
        .toBe("number")
end)

test("error mismatch annotation", function()
    requireError(check("function f(x: number) end f(true)"))
end)

test("union() strings both noncofinite", function()
    expectType(requireNoErrors(check([[
        let x: simplify<"hello" | "hi" | "hello"> = "hi"
    ]])), "x").toBe("\"hello\" | \"hi\"")
end)

test("union() strings mismatching", function()
    local result = requireNoErrors(check([[
        let x: simplify<"a" | (string & ~"a")> = "hello"
        let y: simplify<"a" | (string & ~"b")> = "a"
        let z: simplify<~"a" | "a"> = true
        let x_: simplify<(string & ~"a") | "a"> = "hello"
        let y_: simplify<(string & ~"b") | "a"> = "a"
        let z_: simplify<"a" | ~"a"> = true
    ]]))

    expectType(result, "x").toBe("string")
    expectType(result, "y").toBe("string & ~\"b\"")
    expectType(result, "z").toBe("unknown")
    expectType(result, "x_").toBe("string")
    expectType(result, "y_").toBe("string & ~\"b\"")
    expectType(result, "z_").toBe("unknown")
end)

test("union() strings both cofinite", function()
    local result = requireNoErrors(check([[
        let x: simplify<(string & ~"a") | (string & ~"a")> = "b"
        let y: simplify<(string & ~"a") | (string & ~"b")> = "hello"
        let z: simplify<(string & ~"a" & ~"b") | (string & ~"b" & ~"c")> = "hello"
    ]]))

    expectType(result, "x").toBe("string & ~\"a\"")
    expectType(result, "y").toBe("string")
    expectType(result, "z").toBe("string & ~\"b\"")
end)

test("intersect() strings both noncofinite", function()
    local result = requireNoErrors(check([[
        let x: simplify<("hello" | "hi") & "hi"> = "hi"
        let y: simplify<"hi" & "hello"> = valuenever
    ]]))

    expectType(result, "x").toBe("\"hi\"")
    expectType(result, "y").toBe("never")
end)

test("intersect() strings both cofinite", function()
    expectType(requireNoErrors(check([[
        let x: simplify<~"hello" & ~"hi"> = "bye"
    ]])), "x").toBe("~(\"hello\" | \"hi\")")
end)

test("intersect() strings mismatching", function()
    local result = requireNoErrors(check([[
        let x: simplify<~"hello" & "hi"> = "hi"
        let y: simplify<"hello" & ~"hi"> = "hello"
        let z: simplify<"hi" & ~"hi"> = valuenever
        let w: simplify<~"hi" & "hi"> = valuenever
    ]]))

    expectType(result, "x").toBe("\"hi\"")
    expectType(result, "y").toBe("\"hello\"")
    expectType(result, "z").toBe("never")
    expectType(result, "w").toBe("never")
end)

test("isFunctionSubtypeOf() equivalent generics subtyping instantiation", function()
    requireError(
        check([[
            let x: <T>(T) -> T = valuenever
            let y: <U>(U) -> U = x
            let z: <A, B>(A | B) -> A = x
            let w: <C, D>(C) -> C | D = x
        ]]),
        "Type error: '<T>(T) -> T' is not '<A, B>(A | B) -> A'. "
            .. "\n* 'T' would have to be 'A' while being called with 'A | B'."
    )
end)

test("union() generics", function()
    expectType(requireNoErrors(check([[
        let x: simplify<<T, U>(T | U) -> U | T> = valuenever
    ]])), "x").toBe("<T, U>(T | U) -> T | U")
end)

test("function call instantiation of generics", function()
    expectType(requireNoErrors(check([[
        function f<T>(l: { T })
            return l[1]
        end

        let x = f({ 1, true })
    ]])), "x").toBe("true | number")
end)

test("intersection of generics", function()
    expectType(requireNoErrors(check([[
        function f<T>(): simplify<T & T>
            return valuenever
        end
    ]])), "f").toBe("<T>() -> T")
end)

test("bad recursive bounds", function()
    local result = requireNoErrors(check([[
        function a(x1, y1)
            x1 = y1
            y1 = x1
        end

        function b(x2, y2)
            x2 = y2
            y2 = x2
            return x2
        end

        function c(x3, y3)
            x3 = y3
            y3 = x3
            return y3
        end

        function d(x4, y4)
            x4 = y4
            y4 = x4
            return { x4, y4 }
        end
    ]]))

    expectType(result, "a").toBe("<T>(T, T) -> T")
    expectType(result, "b").toBe("<T>(T, T) -> T")
    expectType(result, "c").toBe("<T>(T, T) -> T")
    expectType(result, "d").toBe("<T>(T, T) -> { T }")
end)

test("free type with lower bound generalizes to union", function()
    expectType(requireNoErrors(check([[
        function f(x, y)
            if y then
                x = 1
            end

            return x
        end
    ]])), "f").toBe("<T>(number | T, unknown) -> number | T")
end)

test("higher order function", function()
    expectType(requireNoErrors(check([[
        function f(x, g)
            return g(x)
        end
    ]])), "f").toBe("<T, U>(T, T -> U) -> U")
end)

test("return lower bounds generic", function()
    expectType(requireNoErrors(check([[
        function f(x, y, c)
            if c then
                return x
            else
                return y
            end
        end
    ]])), "f").toBe("<T, U>(T | U, U, unknown) -> T | U")
end)

test("infer() Call pass variadic", function()
    expectType(requireNoErrors(check([[
        function f(g, ...)
            g(...)
        end
    ]])), "f").toBe("<T, U>((...T) -> U, ...T) -> U")
end)

--[=[
test("infer() Call np", function()
    requireNoErrors(check([[
        type Red = \"red\"
        type Blue = \"blue\"
        type Color = Red | Blue
        type Coloring = Color -> Color -> boolean
        type Uncolorable = Color -> Color -> false

        type F = (Red -> Red -> false)
            & (Red -> Blue -> false)
            & (Blue -> Red -> false)
            & (Blue -> Blue -> false)

        let f: F = valuenever
        let fUncolorable: Uncolorable = f
    ]]))
end)
]=]--

test("list polarity", function()
    expectType(requireNoErrors(check([[
        function f(l, x)
            l[1] = x
            return nil
        end
    ]])), "f").toBe("<T>({ write T }, T) -> nil")
end)

test("generics don't flow down", function()
    expectType(requireNoErrors(check([[
        function doWith<T>(f: T -> T, x: T)
            f(x)
        end

        let y = doWith(function(x) -- `x` should be a free type here, not `T`.
            x + 1
        end, 1)
    ]])), "y").toBe("number")
end)

test("do not absorb arguments across incompatible non-curried overloads", function()
    requireError(check([[
        let f: ((true, true) -> number) & ((false, false) -> number) = valuenever
        let g: (boolean, boolean) -> number = f
    ]]))
end)

--[=[
test("omega combinator is not infinitely reduced", function()
    check([[
        type omega = apply<<T>(T) -> apply<T, T>, <U>(U) -> apply<U, U>>
    ]])
end)

test("Y combinator is not infinitely reduced", function()
    check([[
        type Y = <T>(T) -> apply<<U>(U) -> apply<T, apply<U, U>>, <V>(V) -> apply<T, apply<V, V>>>
        type f = apply<Y, number -> number>
    ]])
end)
]=]--

test("list insert rw", function()
    expectType(requireNoErrors(check([[
        function insert<T>(into: { T }, value: T)
            into[#into] = value
        end

        let l = {}
        insert(l, "hello")
        insert(l, "world")
    ]])), "l").toBe("{ \"hello\" | \"world\" }")
end)

test("list insert r", function()
    expectType(requireError(check([[
        function insert<T>(into: { read T }, value: T)
            into[#into] = value
        end

        let l = {}
        insert(l, "hello")
        insert(l, "world")
    ]])), "l").toBe("{ unknown }")
end)

test("list insert w", function()
    expectType(requireNoErrors(check([[
        function insert<T>(into: { write T }, value: T)
            into[#into] = value
        end

        let l = {}
        insert(l, "hello")
        insert(l, "world")
    ]])), "l").toBe("{ \"hello\" | \"world\" }")
end)

local function runTests(prefix: string?)
    if prefix then
        print(`Running all tests with prefix "{ prefix }".\n`)
    else
        print(`Running all tests.\n`)
    end

    local succeeded = 0
    local failed = 0

    for _, t in tests do
        if prefix and string.find(t.name, prefix) ~= 1 then
            continue
        end

        local s, e = pcall(t.run)

        if s then
            succeeded += 1
        else
            print(`"{ t.name }" failed: { e }`)
            failed += 1
        end
    end

    print(`{ checks } checks. { succeeded } tests succeeded, { failed } failed.`)
end

return runTests
