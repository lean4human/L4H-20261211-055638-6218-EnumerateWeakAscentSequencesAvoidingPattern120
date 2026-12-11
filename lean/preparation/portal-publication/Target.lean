import Mathlib

def wishpool_target_prop : Prop :=
  let weakAscents := fun (word : List ℕ) (prefixLength : ℕ) =>
    ((List.range (prefixLength - 1)).filter
      (fun j => decide (word[j]! ≤ word[j + 1]!))).length
  let weakAscent := fun (word : List ℕ) =>
    (word = [] ∨ word[0]! = 0) ∧
    ∀ i : ℕ, 0 < i → i < word.length →
      word[i]! ≤ weakAscents word i + 1
  let avoids120 := fun (word : List ℕ) =>
    ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < word.length ∧
      word[k]! < word[i]! ∧ word[i]! < word[j]!
  let numberAvoiding := fun (n : ℕ) =>
    ({word : List ℕ | word.length = n ∧ weakAscent word ∧ avoids120 word}).ncard
  let countExtensions : ℕ → ℕ → ℕ → Finset ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Finset ℕ → ℕ)
      (fun _ _ _ => 1)
      (fun _ count upper last seen =>
        (Finset.range (upper + 1)).sum (fun value =>
          let shift := (seen.filter (fun entry => entry < value)).sup id
          let nextSeen := ((insert value seen).filter (fun entry => shift ≤ entry)).image
            (fun entry => entry - shift)
          count (upper - shift + (if last ≤ value then 1 else 0))
            (value - shift) nextSeen))
  numberAvoiding 0 = 1 ∧
    ∀ n : ℕ, numberAvoiding (n + 1) = countExtensions n 1 0 ({0} : Finset ℕ)
