# Console Input Grammar (v0.2)

The console is a front end only. It parses what is typed, builds a v0.2 claim, and hands it to the frozen v0.2 checkers unchanged. It never computes a result itself.

## Typed line

    line        := comparison | expr
    comparison  := ("le" | "lt" | "eq") "(" term "," term ")"
    term        := expr | est
    est         := "est(" expr "," bound ")"
    bound       := "hw=" expr | "hw2=" expr | "[" expr "," expr "]"
    expr        := sum
    sum         := prod (("+" | "-") prod)*
    prod        := unary (("*" | "/") unary)*
    unary       := "-" unary | atom
    atom        := integer | "(" expr ")"

- Numbers are integers. A fraction is written with "/", for example 1/2. Results are shown in lowest terms.
- A bare expr shows its exact rational value. This is the one case where the console reports something the kernel did not decide; it must be labelled "value", never Holds.
- hw= is a half-width, hw2= a squared half-width, [lo, hi] an interval. Intervals use the midpoint as centre (A4.2).
- est() builds the suite's existing estimate-value form (as in ES-01). If the frozen kernel does not accept a typed bound in some position, the console says "not available in v0.2" and does not invent one.

## Rejections (shown as Format error, never Holds or Fails)

- Decimals such as 0.5. Hint: write 1/2.
- ge or gt. Hint: show the swapped le / lt form, but do not run it.
- Wrong argument count (A4.4).
- Division by zero, unknown names, unbalanced brackets.

## Output

One result line: Holds, Fails, Undetermined, or Format error, plus the kernel's reason. Below it, a collapsed "claim sent" section showing the exact JSON claim, so the reader learns the format. If both the Python and the Rust checker are wired in, show both answers and flag any disagreement in red.

## Second tab

Paste a full claim entry or a suite file and run it through the frozen checker, showing each entry's result.
