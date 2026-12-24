universe u

section
variable (α : Type u)

abbrev idOf (a : α) : α := a

private variable (β : Type u)

abbrev constOf (a : α) (_ : β) : α := a
end

section Named
def two : Nat := 2
end Named
