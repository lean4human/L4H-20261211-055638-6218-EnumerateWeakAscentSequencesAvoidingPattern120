import Target

def wa (w : List ℕ) (i : ℕ) :=
  ((List.range (i-1)).filter (fun j => decide (w[j]! ≤ w[j+1]!))).length

def weakW (w : List ℕ) :=
  (w = [] ∨ w[0]! = 0) ∧ ∀ i : ℕ, 0 < i → i < w.length → w[i]! ≤ wa w i + 1

def avW (w : List ℕ) :=
  ¬ ∃ i j k : ℕ, i < j ∧ j < k ∧ k < w.length ∧ w[k]! < w[i]! ∧ w[i]! < w[j]!

def okW (w : List ℕ) := weakW w ∧ avW w

def lowW (w : List ℕ) (x : ℕ) :=
  ∀ i j : ℕ, i < j → j < w.length → w[i]! < w[j]! → w[i]! ≤ x

variable {w : List ℕ} {x : ℕ}

lemma oldW (w : List ℕ) (x i : ℕ) (hi : i < w.length) :
    (w ++ [x])[i]! = w[i]! := by
  rw [getElem!_pos _ _ (by simp; omega),getElem!_pos w i hi,List.getElem_append_left hi]

lemma endW (w : List ℕ) (x : ℕ) : (w ++ [x])[w.length]! = x := by
  rw [getElem!_pos _ _ (by simp)]
  simp

lemma waOld (w : List ℕ) (x i : ℕ) (hi : i ≤ w.length) :
    wa (w ++ [x]) i = wa w i := by
  unfold wa
  congr 1
  apply List.filter_congr
  intro j hj
  rw [List.mem_range] at hj
  rw [oldW _ _ _ (by omega),oldW _ _ _ (by omega)]

lemma waStep (w : List ℕ) (x : ℕ) (hw : 0 < w.length) :
    wa (w ++ [x]) (w ++ [x]).length = wa w w.length +
      (if w[w.length-1]! ≤ x then 1 else 0) := by
  rw [← waOld w x w.length le_rfl]
  unfold wa
  rw [List.length_append,List.length_singleton,Nat.add_sub_cancel,
    show List.range w.length = List.range (w.length-1) ++ [w.length-1] by
      rw [← List.range_succ,show (w.length-1).succ = w.length by omega],List.filter_append,List.length_append]
  simp [oldW w x (w.length-1) (by omega),Nat.sub_add_cancel hw,endW, List.filter]
  <;> split <;> simp_all

lemma weakStep (w : List ℕ) (x : ℕ) (hw : 0 < w.length) :
    weakW (w ++ [x]) ↔ weakW w ∧ x ≤ wa w w.length + 1 := by
  have hn : w ≠ [] := by rintro rfl; simp at hw
  simp only [weakW,List.length_append,List.length_singleton,oldW w x 0 hw,
    List.append_eq_nil_iff,hn,false_and,false_or]
  constructor
  · rintro ⟨e,h⟩
    refine ⟨⟨e,?_⟩,?_⟩
    · intro i hi he
      simpa only [oldW w x i he,waOld w x i he.le] using h i hi (by omega)
    simpa only [endW,waOld w x w.length le_rfl] using h w.length hw (by omega)
  rintro ⟨⟨e,h⟩,h'⟩
  refine ⟨e,?_⟩
  intro i hi he
  by_cases t : i = w.length
  · subst i; rw [endW,waOld _ _ _ le_rfl]; exact h'
  rw [oldW _ _ _ (by omega),waOld _ _ _ (by omega)]
  exact h i hi (by omega)

lemma avStep (w : List ℕ) (x : ℕ) :
    avW (w ++ [x]) ↔ avW w ∧ lowW w x := by
  constructor
  · intro h
    constructor
    · rintro ⟨i,j,k,a,b,c,d,e⟩
      apply h
      refine ⟨i,j,k,a,b,by simp; omega,?_⟩
      rw [oldW _ _ k c,oldW _ _ i (by omega),oldW _ _ j (by omega)]
      exact ⟨d,e⟩
    intro i j a b c
    by_contra! d
    apply h
    refine ⟨i,j,w.length,a,b,by simp,?_⟩
    rw [endW,oldW _ _ i (by omega),oldW _ _ j b]
    exact ⟨d,c⟩
  rintro ⟨h,l⟩ ⟨i,j,k,a,b,c,d,e⟩
  simp only [List.length_append,List.length_singleton] at c
  rw [oldW _ _ i (by omega)] at d e
  rw [oldW _ _ j (by omega)] at e
  by_cases t : k = w.length
  · subst k
    rw [endW] at d
    exact (l i j a b e).not_gt d
  rw [oldW _ _ k (by omega)] at d
  exact h ⟨i,j,k,a,b,by omega,d,e⟩

lemma lowStep (w : List ℕ) (x y : ℕ) :
    lowW (w ++ [x]) y ↔ lowW w y ∧
      ∀ i : ℕ, i < w.length → w[i]! < x → w[i]! ≤ y := by
  constructor
  · intro h
    constructor
    · intro i j a b
      have t := h i j a (by simp; omega)
      rw [oldW _ _ i (by omega),oldW _ _ j b] at t
      exact t
    intro i a
    have t := h i w.length a (by simp)
    rw [oldW _ _ i a,endW] at t
    exact t
  rintro ⟨h,k⟩ i j a b
  simp only [List.length_append,List.length_singleton] at b
  rw [oldW _ _ i (by omega)]
  by_cases e : j = w.length
  · subst j
    rw [endW]
    exact k i a
  rw [oldW _ _ j (by omega)]
  exact h i j a (by omega)


def ws (w : List ℕ) (b u l : ℕ) (S : Finset ℕ) :=
  0 < w.length ∧ okW w ∧ b + u = wa w w.length + 1 ∧
  b + l = w[w.length-1]! ∧ (∀ y, lowW w y ↔ b ≤ y) ∧
  ∀ z, z ∈ S ↔ ∃ i : ℕ, i < w.length ∧ w[i]! = b + z

def shiftW (S : Finset ℕ) (v : ℕ) := (S.filter (fun z => z < v)).sup id
def nextW (S : Finset ℕ) (v d : ℕ) :=
  ((insert v S).filter (fun z => d ≤ z)).image (fun z => z-d)

variable {b u l v : ℕ} {S : Finset ℕ}

lemma shiftLe (S : Finset ℕ) (v : ℕ) : shiftW S v ≤ v := by
  apply Finset.sup_le
  intro z hz
  exact (Finset.mem_filter.mp hz).2.le

lemma wsLow (h : ws w b u l S) (v y : ℕ) :
    lowW (w ++ [b+v]) y ↔ b + shiftW S v ≤ y := by
  obtain ⟨_,_,_,_,lo,mem⟩ := h
  rw [lowStep,lo]
  constructor
  · rintro ⟨e,f⟩
    have j : shiftW S v ≤ y-b := by
      apply Finset.sup_le
      intro z hz
      obtain ⟨hz,hv⟩ := Finset.mem_filter.mp hz
      obtain ⟨i,hi,he⟩ := (mem z).mp hz
      have := f i hi (by omega)
      change z ≤ y-b
      omega
    omega
  intro j
  refine ⟨by omega,?_⟩
  intro i hi hv
  by_cases e : b ≤ w[i]!
  · have z : w[i]!-b ∈ S := (mem _).mpr ⟨i,hi,by omega⟩
    have t : w[i]!-b ≤ shiftW S v :=
      Finset.le_sup (f:=id) (Finset.mem_filter.mpr ⟨z,by omega⟩)
    omega
  omega

lemma wsNext (h : ws w b u l S) (hv : v ≤ u) :
    let d := shiftW S v
    ws (w ++ [b+v]) (b+d) (u-d + if l ≤ v then 1 else 0) (v-d) (nextW S v d) := by
  intro d
  have hd : d ≤ v := shiftLe _ _
  have low := wsLow h v
  obtain ⟨hw,⟨weak,av⟩,top,last,lo,mem⟩ := h
  refine ⟨by simp,⟨(weakStep _ _ hw).mpr ⟨weak,by omega⟩,
    (avStep _ _).mpr ⟨av,(lo _).mpr (by omega)⟩⟩,?_,?_,low,?_⟩
  · rw [waStep w _ hw,← last]
    simp only [Nat.add_le_add_iff_left]
    omega
  · rw [List.length_append,List.length_singleton,Nat.add_sub_cancel,endW]
    omega
  intro z
  simp only [nextW,Finset.mem_image,Finset.mem_filter,Finset.mem_insert,
    List.length_append,List.length_singleton]
  constructor
  · rintro ⟨t,⟨ht,he⟩,hz⟩
    rcases ht with rfl|ht
    · exact ⟨w.length,by omega,by rw [endW]; omega⟩
    obtain ⟨i,hi,hx⟩ := (mem t).mp ht
    exact ⟨i,by omega,by rw [oldW _ _ _ hi]; omega⟩
  rintro ⟨i,hi,hx⟩
  refine ⟨d+z,⟨?_,by omega⟩,by omega⟩
  by_cases eq : i = w.length
  · subst i; rw [endW] at hx; left; omega
  rw [oldW _ _ i (by omega)] at hx
  right
  exact (mem _).mpr ⟨i,by omega,by omega⟩

lemma wsZero : ws [0] 0 1 0 {0} := by
  simp [ws,okW,weakW,avW,lowW,wa]
  <;> intros <;> omega




def wc : ℕ → ℕ → ℕ → Finset ℕ → ℕ :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Finset ℕ → ℕ)
      (fun _ _ _ => 1)
      (fun _ count upper last seen =>
        (Finset.range (upper + 1)).sum (fun value =>
          let shift := (seen.filter (fun entry => entry < value)).sup id
          let nextSeen := ((insert value seen).filter (fun entry => shift ≤ entry)).image
            (fun entry => entry - shift)
          count (upper - shift + (if last ≤ value then 1 else 0))
            (value - shift) nextSeen))


lemma okPrefix (w t : List ℕ) (hw : 0 < w.length) (h : okW (w ++ t)) : okW w := by
  induction t using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton t x ih =>
    rw [← List.append_assoc] at h
    exact ih ⟨((weakStep _ _ (by simp; omega)).mp h.1).1,((avStep _ _).mp h.2).1⟩

lemma wCount (n : ℕ) (h : ws w b u l S) :
    ∃ F : Finset (List ℕ), F.card = wc n u l S ∧
      ∀ t : List ℕ, t ∈ F ↔ t.length = n ∧ okW (w ++ t) := by
  induction n generalizing w b u l S with
  | zero =>
    refine ⟨{[]},by simp [wc],?_⟩
    intro t
    cases t <;> simp [h.2.1]
  | succ n ih =>
    have H : ∀ v, ∃ F : Finset (List ℕ), v ≤ u →
        F.card = wc n (u-shiftW S v + if l ≤ v then 1 else 0)
          (v-shiftW S v) (nextW S v (shiftW S v)) ∧
        ∀ t : List ℕ, t ∈ F ↔ t.length = n ∧ okW ((w ++ [b+v]) ++ t) := by
      intro v
      by_cases hv : v ≤ u
      · obtain ⟨F,e⟩ := ih (wsNext h hv)
        exact ⟨F,fun _ => e⟩
      exact ⟨∅,fun j => (hv j).elim⟩
    choose F hF using H
    let B := fun v => (F v).image (List.cons (b+v))
    refine ⟨(Finset.range (u+1)).biUnion B,?_,?_⟩
    · have dis : Set.PairwiseDisjoint (↑(Finset.range (u+1))) B := by
        intro i _ j _ ne
        rw [Function.onFun,Finset.disjoint_left]
        intro t hi hj
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hi
        obtain ⟨c,_,eq⟩ := Finset.mem_image.mp hj
        simp at eq
        omega
      rw [Finset.card_biUnion dis]
      unfold wc
      simp only [Nat.rec]
      apply Finset.sum_congr rfl
      intro v hv
      have he : Function.Injective (List.cons (b+v)) := by intro a c e; simpa using e
      unfold B
      rw [Finset.card_image_of_injective _ he]
      exact (hF v (by simp at hv; omega)).1
    intro t
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨v,hv,ht⟩
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
      have e := ((hF v (by simp at hv; omega)).2 a).mp ha
      simpa [e.1] using e
    rintro ⟨len,ok⟩
    cases t with
    | nil => simp at len
    | cons x t =>
      have hh : okW ((w ++ [x]) ++ t) := by simpa using ok
      have e := okPrefix (w ++ [x]) t (by simp) hh
      have lb := (h.2.2.2.2.1 x).mp (((avStep w x).mp e.2).2)
      have ub := ((weakStep w x h.1).mp e.1).2
      have top := h.2.2.1
      have hv : x-b ≤ u := by omega
      refine ⟨x-b,Finset.mem_range.mpr (by omega),Finset.mem_image.mpr ⟨t,?_,?_⟩⟩
      · rw [(hF _ hv).2,Nat.add_sub_of_le lb]
        exact ⟨by simpa using len,hh⟩
      rw [Nat.add_sub_of_le lb]



def wSet (n : ℕ) := {w : List ℕ | w.length = n ∧ weakW w ∧ avW w}

lemma wTotal (n : ℕ) : (wSet (n+1)).ncard = wc n 1 0 {0} := by
  obtain ⟨F,hF,mem⟩ := wCount n wsZero
  have e : wSet (n+1) = ↑(F.image (List.cons 0)) := by
    ext w
    change (w.length = n+1 ∧ okW w) ↔ w ∈ F.image (List.cons 0)
    rw [Finset.mem_image]
    constructor
    · rintro ⟨len,h⟩
      cases w with
      | nil => simp at len
      | cons a t =>
        have ha : a = 0 := by simpa using h.1.1
        subst a
        exact ⟨t,(mem t).mpr ⟨by simpa using len,h⟩,rfl⟩
    rintro ⟨t,ht,rfl⟩
    obtain ⟨l,h⟩ := (mem t).mp ht
    exact ⟨by simp [l],h⟩
  have inj : Function.Injective (List.cons (0:ℕ)) := by intro a b h; simpa using h
  rw [e,Set.ncard_coe_finset,Finset.card_image_of_injective _ inj,hF]

theorem wishpool_solution : wishpool_target_prop := by
  change (wSet 0).ncard = 1 ∧ ∀ n, (wSet (n+1)).ncard = wc n 1 0 {0}
  refine ⟨?_,wTotal⟩
  have e : wSet 0 = {[]} := by
    ext t
    cases t <;> simp [wSet,weakW,avW]
  rw [e,Set.ncard_singleton]
