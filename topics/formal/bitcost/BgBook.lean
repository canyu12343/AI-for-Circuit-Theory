import BgRows
namespace LP

abbrev Book := List (List Nat × Nat)

inductive Checked : Book→Prop
  | nil : Checked []
  | cons {S:List Nat} {m:Nat} {L:Book} : Approved S m→Checked L→Checked ((S,m)::L)

def lookup (S:List Nat) : Book→Nat
  | []=>0
  | (t,b)::l=>if t=S then b else lookup S l

theorem check_lookup {L:Book} (valid:Checked L) (S:List Nat) :
    Approved S (lookup S L):=by
  induction valid with
  | nil=>exact empty _
  | @cons t m l h _ ih=>
    rw [lookup]
    split
    · next e=>rw [←e];exact h
    exact ih

end LP
