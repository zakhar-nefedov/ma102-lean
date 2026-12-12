import Mathlib
open Classical

open Pointwise

def negSet (S : Set ℝ) : Set ℝ := -S

def set_bound (S : Set ℝ) : Prop := 
  ∃ b : ℝ, ∀ x : S , |(x : ℝ)| ≤ b
def set_bound_spec (S : Set ℝ) (b : ℝ): Prop :=
  ∀ x : S , |(x : ℝ)| ≤ b

def set_bound_above (S : Set ℝ) : Prop := 
  ∃ b : ℝ, ∀ x : S , (x : ℝ) ≤ b
def set_bound_above_spec (S : Set ℝ) (b : ℝ): Prop :=
  ∀ x : S , (x : ℝ) ≤ b

def set_bound_below (S : Set ℝ) : Prop := 
  ∃ b : ℝ, ∀ x : S , (x : ℝ) ≥ b
def set_bound_below_spec (S : Set ℝ) (b : ℝ): Prop :=
  ∀ x : S , (x : ℝ) ≥ b

theorem _at_Sbound_to_both (S : Set ℝ) (habound : set_bound S) : (set_bound_above S) ∧ (set_bound_below S) := by 
  obtain ⟨b, hb⟩ := habound
  have hbound_both : ∀ x : S , -b ≤ (x : ℝ) ∧ (x : ℝ) ≤ b := by
    intro x
    have hn : |(x : ℝ)| ≤ b := by apply hb
    rw[abs_le] at hn
    omega
  have habove1 : ∃ b : ℝ, ∀ x : S, (x : ℝ) ≤ b := by
    use b
    intro x
    exact (hbound_both x).2
  have habove : set_bound_above S := by assumption
  have hbelow1 : ∃ b : ℝ, ∀ x : S, b ≤ (x : ℝ) := by
    use -b
    intro n
    exact (hbound_both n).1
  have hbelow : set_bound_below S := by assumption
  have hboth : set_bound_above S ∧ set_bound_below S := ⟨habove, hbelow⟩
  apply hboth

def set_sup (S : Set ℝ) : Prop := 
  ∃ sup : ℝ, set_bound_above_spec S sup ∧ ∀ b : ℝ, set_bound_above_spec S b → sup ≤ b
def set_sup_spec (S : Set ℝ) (sup : ℝ) : Prop := 
  set_bound_above_spec S sup ∧ ∀ b : ℝ, set_bound_above_spec S b → sup ≤ b


def set_inf (S : Set ℝ) : Prop := 
  ∃ sup : ℝ, set_bound_below_spec S sup ∧ ∀ b : ℝ, set_bound_below_spec S b → sup ≥ b
def set_inf_spec (S : Set ℝ) (sup : ℝ): Prop :=
  set_bound_below_spec S sup ∧ ∀ b : ℝ, set_bound_below_spec S b → sup ≥ b

theorem thm_7_5 (S : Set ℝ) (s1 s2 : ℝ) (hb1 : set_bound_above_spec S s1) (hb2 : set_bound_above_spec S s2) (hss1 : set_sup_spec S s1) (hss2 : set_sup_spec S s2) : s1 = s2 := by
  have hineq1 : s1 ≤ s2 := hss1.2 s2 hb2
  have hineq2 : s2 ≤ s1 := hss2.2 s1 hb1
  have heq : s1 = s2 := by linarith
  apply heq

axiom _at_lub_Sproperty (S : Set ℝ) (hbound : set_bound_above S) : set_sup S 

theorem _at_glb_Sproperty (S: Set ℝ) (hbound : set_bound_below S) : set_inf S := by
  let S' : Set ℝ := {-(x : ℝ) | x ∈ S} 
  obtain ⟨b, hb⟩ := hbound
  have hineq : ∀ x : S, -(x : ℝ) ≤ -b := by intro x; linarith [hb x]
  have hboundu0 : ∀ x : S', (x : ℝ) ≤ -b := by 
    intro x
    have hx : ∃ x_1 ∈ S, -x_1 = x := by apply x.2
    obtain ⟨x', hx'⟩ := hx
    calc -b ≥ - x' := by apply hineq ⟨x', hx'.1⟩
    _= x := by apply hx'.2
  have hboundu : set_bound_above S' := by exact ⟨-b, hboundu0⟩
  have hsupS' : set_sup S' := by apply _at_lub_Sproperty S' hboundu
  obtain ⟨supS', hsupS'⟩ := hsupS'
  have hboundb : set_bound_below_spec S (-supS') := by
    have hboundspec : ∀ x : S', (-x : ℝ) ≥ -supS' := by 
      have h1 : ∀ x : S', (x : ℝ) ≤ supS' := by apply hsupS'.1
      intro x
      linarith [h1 x]
    have hboundspec0 : ∀ x : S, (x : ℝ) ≥ -supS' := by
      intro x
      have hnegxS : -(x : ℝ) ∈ S' := by simp[S']
      linarith[hboundspec (⟨-(x : ℝ), hnegxS⟩)]
    exact hboundspec0
  have hgreatestbound : ∀ b : ℝ, set_bound_below_spec S b → (-supS') ≥ b := by
    intro b hb
    have hlowbound : set_bound_above_spec S' (-b) := by 
      intro x
      have hx : ∃ x_1 ∈ S, -x_1 = x := by apply x.2
      obtain ⟨x', hx'⟩ := hx
      linarith[hb ⟨x', hx'.1⟩]
    have hsupineq : supS' ≤ -b := by apply hsupS'.2 (-b) hlowbound
    linarith
  exact ⟨-supS', ⟨hboundb, hgreatestbound⟩⟩

def interval (I : Set ℝ) : Prop := ∀ (x y z : ℝ), x ∈ I → y ∈ I → x ≤ z → z ≤ y → z ∈ I
def ccinterval_ab (I : Set ℝ) (a b : ℝ): Prop := ∀ x : ℝ, (a ≤ x ∧ x ≤ b) ↔ x ∈ I

theorem _at_intab_to_int (I : Set ℝ) (a b : ℝ) (hint: ccinterval_ab I a b): interval I := by
  intro x y z hx hy hxz hyz
  have habx : a ≤ x ∧ x ≤ b := by apply (hint x).2 hx
  have haby: a ≤ y ∧ y ≤ b := by apply (hint y).2 hy
  have habz : a ≤ z ∧ z ≤ b := by 
    have haz : a ≤ z := by linarith
    have hbz : z ≤ b:= by linarith
    exact ⟨haz, hbz⟩
  apply (hint z).1 habz

theorem thm_7_12 (x y : ℝ) (hxpos : x > 0) : ∃ n : ℕ, y < n * x := by
  by_contra
  have hcontr0 : ¬(∃ n : ℕ, y < n * x) := by trivial
  have hcontr : ∀ n : ℕ, n * x ≤ y := by 
    push Not at hcontr0
    exact hcontr0
  let S : Set ℝ := {n * x | n : ℕ}
  have hsetex : ∀ u : ℝ, u ∈ S → ∃ n : ℕ, u = n * x := by
    intro u hu
    have hS : S = {n * x | n : ℕ} := by trivial
    rw [hS, Set.mem_ofPred_eq] at hu
    obtain ⟨n, hn⟩ := hu
    have h1 : u = n * x:= by linarith[hn]
    exact ⟨n, h1⟩
  have hbound0 : ∀ u : S, (u : ℝ) ≤ y := by
    intro u
    have hxnu : ∃ n : ℕ, (u : ℝ) = n * x := by exact hsetex (u : ℝ) u.property
    obtain ⟨n, hn⟩ := hxnu
    rw[hn]
    exact hcontr n
  have hbound : set_bound_above S := by
    exact ⟨y, hbound0⟩
  have hSsup : set_sup S := by apply _at_lub_Sproperty S hbound
  obtain ⟨sup, hsup⟩ := hSsup
  have humx : ∃ m : ℕ, sup - x < m * x := by
    by_contra
    have hn0 : ¬(∃ m : ℕ, sup - x < m * x) := by trivial
    have hn : ∀ m : ℕ, sup - x ≥ m * x := by 
      push Not at hn0
      exact hn0
    have hn2 : set_bound_above_spec S (sup - x) := by 
      have hbnd : ∀ u : S, (u : ℝ) ≤ sup - x := by
        intro u
        have hxnu : ∃ m : ℕ, (u : ℝ) = m * x := by exact hsetex (u : ℝ) u.property
        obtain ⟨m, hm⟩ := hxnu
        rw[hm]
        exact hn m
      exact hbnd
    have hssxineq : sup - x < sup := by linarith
    have hc0 : set_bound_above_spec S (sup - x) ∧ sup - x < sup := by exact ⟨hn2, hssxineq⟩
    have hcl : ∃ b : ℝ, set_bound_above_spec S b ∧ b < sup := by
      exact ⟨(sup - x), hc0⟩
    have hcg : ∀ b : ℝ, set_bound_above_spec S b → b ≥ sup := by apply hsup.2
    obtain ⟨b, hb, hi⟩ := hcl
    have hb_ge : b ≥ sup := hcg b hb
    linarith
  obtain ⟨m, hm⟩ := humx
  have heq1 : (m + 1) * x > sup := by linarith
  let u' := (m + 1) * x
  have hm1xS : u' ∈ S := by
    have hS : S = {n * x | n : ℕ} := by trivial
    rw[hS]
    refine ⟨m + 1, ?_⟩
    push_cast
    rfl
  have hsupS : ∀ u : S, (u : ℝ) ≤ sup := by apply hsup.1
  have hle : u' ≤ sup := hsupS ⟨u', hm1xS⟩
  dsimp [u'] at hle heq1
  linarith

theorem thm_7_18a (x y : ℝ) : |x * y| = |x| * |y| := by
  rcases lt_trichotomy x 0 with hxn | rfl | hxp
  · rcases lt_trichotomy y 0 with hyn | rfl | hyp
    · have hif : x < 0 ∧ y < 0 := by trivial
      have hx : x < 0 := hif.1
      have hax : |x| = -x:= abs_of_neg hx
      have hy : y < 0 := hif.2
      have hay : |y| = -y:= abs_of_neg hy
      have hmul : x * y > 0 := by nlinarith
      calc |x * y| = x * y := abs_of_pos hmul
      _= (-x) * (-y) := by ring
      _= |x| * |y| := by rw[hax, hay]
    · have hx0 : x * 0 = 0 := by linarith
      have h0 : |(0 : ℝ)| = 0 := by simp
      calc |x * 0| = |0| := by congr 1
      _= |0| * |x| := by ring
      _= |x| * |0| := by linarith
    · have hif : x < 0 ∧ y > 0 := by trivial
      have hx : x < 0 := hif.1
      have hax : |x| = -x:= abs_of_neg hx
      have hy : y > 0 := hif.2
      have hay : |y| = y:= abs_of_pos hy
      have hmul : x * y < 0 := by nlinarith
      calc |x * y| = - (x * y) := abs_of_neg hmul
      _= (-x) * (y) := by ring
      _= |x| * |y| := by rw[hax, hay] 
  · have hx0 : 0 * y = 0 := by linarith
    have h0 : |(0 : ℝ)| = 0 := by simp
    calc |0 * y| = |0| := by congr 1
    _= |0| * |y| := by ring
  · rcases lt_trichotomy y 0 with hyn | rfl | hyp
    · have hif : x > 0 ∧ y < 0 := by trivial
      have hx : x > 0 := hif.1
      have hax : |x| = x:= abs_of_pos hx
      have hy : y < 0 := hif.2
      have hay : |y| = -y:= abs_of_neg hy
      have hmul : x * y < 0 := by nlinarith
      calc |x * y| = -(x * y) := abs_of_neg hmul
      _= (x) * (-y) := by ring
      _= |x| * |y| := by rw[hax, hay]
    · have hx0 : x * 0 = 0 := by linarith
      have h0 : |(0 : ℝ)| = 0 := by simp
      calc |x * 0| = |0| := by congr 1
      _= |0| * |x| := by ring
      _= |x| * |0| := by linarith
    · have hif : x > 0 ∧ y > 0 := by trivial
      have hx : x > 0 := hif.1
      have hax : |x| = x:= abs_of_pos hx
      have hy : y > 0 := hif.2
      have hay : |y| = y:= abs_of_pos hy
      have hmul : x * y > 0 := by nlinarith
      calc |x * y| = (x * y) := abs_of_pos hmul
      _= (x) * (y) := by ring
      _= |x| * |y| := by rw[hax, hay] 
  
theorem thm_7_18b (x y : ℝ) : |x + y| ≤ |x| + |y| := by
  rcases lt_trichotomy (x + y) 0 with hxyn | hxy0 | hxyp
  · have h1 : |x + y| = -(x + y) := abs_of_neg hxyn
    have hx : |-x| ≥ -x := le_abs_self (-x)
    have hy : |-y| ≥ -y := le_abs_self (-y)
    calc |x| + |y| = |-x| + |-y| := by simp
    _≥ (-x) + (-y) := by linarith
    _= -(x + y) := by ring
    _= |x + y| := by linarith
  · have h1 : |x + y| = |0| := by congr 1
    have h2 : x + y = 0 := by apply hxy0
    have hx : |x| ≥ x := le_abs_self (x)
    have hy : |y| ≥ y := le_abs_self (y)
    calc |x| + |y| ≥ (x) + (y) := by linarith
    _= (x + y) := by ring
    _= 0 := by linarith
    _= |0| := by simp
    _= |x + y| := by linarith
  · have h1 : |x + y| = (x + y) := abs_of_pos hxyp
    have hx : |x| ≥ x := le_abs_self (x)
    have hy : |y| ≥ y := le_abs_self (y)
    calc |x| + |y| ≥ (x) + (y) := by linarith
    _= (x + y) := by ring
    _= |x + y| := by linarith

def seq_conv (a : ℕ → ℝ): Prop :=
  ∃ L : ℝ , ∀ ε : ℝ, ε > 0 → ∃ N : ℕ , ∀ n : ℕ, n ≥ N → |a n - L| < ε

def seq_conv_spec (a : ℕ → ℝ) (L : ℝ): Prop := 
  ∀ ε : ℝ, ε > 0 → ∃ N : ℕ , ∀ n : ℕ, n ≥ N → |a n - L| < ε 

theorem _at_const_seq_lim (a : ℕ → ℝ) (c : ℝ) (hconst : ∀ n : ℕ, a n = c): seq_conv_spec a c := by
  intro ε hε
  let N := 0
  have hlim : ∀ n : ℕ, n ≥ N → |a n - c| < ε := by
    intro n hn
    have hanc : a n = c := by apply hconst n
    have hancin : 0 ≤ a n - c := by linarith
    calc |a n - c| = a n - c := abs_of_nonneg hancin
    _= 0 := by linarith
    _< ε := by linarith
  exact ⟨N, hlim⟩

theorem thm_8_11 (a : ℕ → ℝ) (l L : ℝ) (ha_convl : seq_conv_spec a l) (ha_convL : seq_conv_spec a L): l = L := by
  if l = L then
    assumption
  else
    have hNl : ∀ ε : ℝ, ε > 0 → ∃ N : ℕ , ∀ n : ℕ, n ≥ N → |a n - l| < ε := by assumption
    have hNL : ∀ ε : ℝ, ε > 0 → ∃ N : ℕ , ∀ n : ℕ, n ≥ N → |a n - L| < ε := by assumption
    let ε1 := 0.5 * |L - l|
    have hε1 : ε1 > 0 := by positivity
    have hlε : ∃ N : ℕ , ∀ n : ℕ , n ≥ N → |a n - l| < ε1 := by
      apply hNl
      apply hε1
    obtain ⟨N1, hN1⟩ := hlε
    have hLε : ∃ N : ℕ , ∀ n : ℕ , n ≥ N → |a n - L| < ε1 := by
      apply hNL
      apply hε1 
    obtain ⟨N2, hN2⟩ := hLε
    let mn := N1 + N2 +1
    have hmnlε : |a mn - l| < ε1 := hN1 mn (by omega)
    have hmnLε : |a mn - L| < ε1 := hN2 mn (by omega)
    have hmn_sum : |L - l| ≤ |L - a mn| + |a mn - l| := abs_sub_le L (a mn) l
    have hmn_sumε : |L - a mn| + |a mn - l| < 2 * ε1 := by
      rw [abs_sub_comm] at hmnlε 
      rw [abs_sub_comm] at hmnlε hmnLε
      linarith
    have hε_equality : 2 * ε1 = |L - l| := by ring
    exfalso
    linarith
    
theorem thm_8_12 (a b : ℕ → ℝ) (M : ℕ) (L : ℝ) (hab_eqM : ∀ n : ℕ, n ≥ M → a n = b n): seq_conv_spec a L ↔ seq_conv_spec b L := by
  constructor
  · intro ha
    have h_aconvL : seq_conv_spec a L := by assumption
    have h_lε : ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |b n - L| < ε := by
      intro ε' hε
      have h_aε : ∃ N' : ℕ, ∀ n : ℕ, n ≥ N' → |a n - L| < ε' := h_aconvL ε' hε 
      obtain ⟨N1, hN1⟩ := h_aε 
      let N := max N1 M
      have hnleqn : N1 ≤ N := by omega
      have hmleqn : M ≤ N := by omega
      have halimL : ∀ n : ℕ, n ≥ N → |a n - L| < ε' := by 
        intro n nh
        have hnn : n ≥ N1 := by omega
        exact hN1 n (by omega)
      have haneqbn : ∀ n : ℕ, n ≥ N → |a n - L| = |b n - L| := by 
        intro n hn
        have hnm : n ≥ M := by omega
        rw [hab_eqM n hnm]
      have h_blε : ∀ n : ℕ, n ≥ N → |b n - L| < ε' := by 
        intro n hn
        rw [← haneqbn n hn]
        exact halimL n hn
      exact ⟨N, h_blε⟩
    have h_bconvL : seq_conv_spec b L := by apply h_lε
    exact h_bconvL
  · intro hb
    have h_bconvL : seq_conv_spec b L := by assumption
    have h_lε : ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < ε := by
      intro ε' hε
      have h_bε : ∃ N' : ℕ, ∀ n : ℕ, n ≥ N' → |b n - L| < ε' := h_bconvL ε' hε 
      obtain ⟨N1, hN1⟩ := h_bε 
      let N := max N1 M
      have hnleqn : N1 ≤ N := by omega
      have hmleqn : M ≤ N := by omega
      have halimL : ∀ n : ℕ, n ≥ N → |b n - L| < ε' := by 
        intro n nh
        have hnn : n ≥ N1 := by omega
        exact hN1 n (by omega)
      have haneqbn : ∀ n : ℕ, n ≥ N → |b n - L| = |a n - L| := by 
        intro n hn
        have hnm : n ≥ M := by omega
        rw [hab_eqM n hnm]
      have h_alε : ∀ n : ℕ, n ≥ N → |a n - L| < ε' := by 
        intro n hn
        rw [← haneqbn n hn]
        exact halimL n hn
      exact ⟨N, h_alε⟩
    have h_aconvL : seq_conv_spec a L := by apply h_lε
    exact h_aconvL

theorem thm_8_13 (a b L: ℝ) (__hab : a ≤ b) (x : ℕ → ℝ) (h_xconvL : seq_conv_spec x L) (h_intab : ∀ n : ℕ, a ≤ x n ∧ x n ≤ b): a ≤ L ∧ L ≤ b := by 
  by_contra h
  if L > b then
    let ε' := (L - b)/2
    have hεp : ε' > 0 := by 
      have hLb : L > b := by assumption
      have htp : L - b > 0 := by linarith
      have hfp : (L - b)/2 > 0 := by linarith
      exact hfp
    have h_xnε : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → x n > b := by
      have h_Nε : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |x n - L| < ε' := by 
        apply h_xconvL
        apply hεp
      obtain ⟨N1, hN1⟩ := h_Nε
      have h_xn_Lε :∀ n : ℕ, n ≥ N1 → x n > L - ε' := by
        intro n hn
        have h_abs : |x n - L| < ε' := hN1 n hn
        rw[abs_lt] at h_abs
        linarith
      have hLε_frac : L - ε' = (L + b)/2 := by ring
      have hlbfrac_b : (L + b)/2 > b := by linarith
      have hxnb : ∀ n : ℕ, n ≥ N1 → x n > b := by
        intro n hn
        calc x n > L - ε' := by exact h_xn_Lε n hn
        _= (L + b)/2 := by apply hLε_frac
        _> b := by apply hlbfrac_b
      exact ⟨N1 , hxnb⟩ 
    obtain ⟨N1, hN1⟩ := h_xnε
    let n' := N1 + 1
    have hxnlb : x n' ≤ b := by exact (h_intab n').2
    have hnn1 : n' > N1 := by omega
    have hxngb : x n' > b := by
      exact hN1 n' (by omega)
    linarith
  else
    have hllb : L ≤ b := by linarith
    have hlla : L < a := by
      by_contra hneg
      push Not at hneg
      exact h ⟨hneg, hllb⟩
    let ε' := (a - L)/2
    have hεp : ε' > 0 := by 
      have hLa : L < a := by assumption
      have htp : a - L > 0 := by linarith
      have hfp : (a - L)/2 > 0 := by linarith
      exact hfp
    have h_xnε : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → x n < a := by
      have h_Nε : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |x n - L| < ε' := by 
        apply h_xconvL
        apply hεp
      obtain ⟨N1, hN1⟩ := h_Nε
      have h_xn_Lε :∀ n : ℕ, n ≥ N1 → x n < L + ε' := by
        intro n hn
        have h_abs : |x n - L| < ε' := hN1 n hn
        rw[abs_lt] at h_abs
        linarith
      have hLε_frac : L + ε' = (L + a)/2 := by ring
      have hlbfrac_a : (L + a)/2 < a := by linarith
      have hxna : ∀ n : ℕ, n ≥ N1 → x n < a := by
        intro n hn
        calc x n < L + ε' := by exact h_xn_Lε n hn
        _= (L + a)/2 := by apply hLε_frac
        _< a := by apply hlbfrac_a
      exact ⟨N1 , hxna⟩ 
    obtain ⟨N1, hN1⟩ := h_xnε
    let n' := N1 + 1
    have hxnla : x n' ≥ a := by exact (h_intab n').1
    have hnn1 : n' > N1 := by omega
    have hxngb : x n' < a := by
      exact hN1 n' (by omega)
    linarith

theorem thm_8_15 (n : ℕ) : ∀ x : ℝ, -1 ≤ x → (1 + x)^n ≥ (1+ (n : ℝ) * x) := by
  induction n with
  | zero => simp
  | succ n' ih =>
    intro x hx
    set hx_geq : -1 ≤ x := by assumption
    calc (1 + x)^(n' + 1) = (1 + x) * (1 + x)^n' := by ring
      _ ≥ (1 + x) * (1 + (n' : ℝ) * x) := by exact mul_le_mul_of_nonneg_left (ih x hx) (by nlinarith)
      _ = 1 + (n' : ℝ) * x + x + (n' : ℝ) * x^2 := by ring
      _ ≥ 1 + (((n' + 1) : ℕ) : ℝ) * x := by 
        have h : (n' : ℝ) * x^2 ≥ 0 := by positivity
        push_cast
        nlinarith

theorem thm_8_16 (x : ℝ) (h_absx1 : -1 < x ∧ x < 1) (a : ℕ → ℝ) (haseqr : ∀n : ℕ, a n = x^n) : seq_conv_spec a 0 := by
  if x = 0 then
    have heq0: ∀n : ℕ, n ≠ 0 → a n = 0 := by 
      intro n hn
      have h0neq0 :(0 : ℝ)^n= 0:= by
        exact zero_pow (hn)
      have haeqa : x = 0 := by assumption
      calc a n = x^n := by apply haseqr
      _= (0 : ℝ)^n  := by rw[haeqa]
      _= (0 : ℝ) := by apply h0neq0
    have hconv0 : ∀ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - 0| < ε := by
      intro ε' hε'
      let N1 := 1
      have haNconv: ∀ n : ℕ, n ≥ N1 → |a n - 0| < ε' := by
        intro n nh
        have hnneq0: n ≠ 0 := by omega
        calc |a n - 0| = |0 - 0| := by rw[heq0 n hnneq0]
        _= |0| := by ring
        _= 0 := by rw[abs_zero]
        _<ε' := by apply hε'
      exact ⟨N1, haNconv⟩
    apply hconv0  
  else
    have hneq0 : x ≠ 0 := by omega
    have hf1 : 1 < 1/|x| := by
      have habsleq1 : |x| < 1 := abs_lt.mpr h_absx1
      have habsg0 : 0 < |x| := abs_pos.mpr hneq0
      exact one_lt_one_div habsg0 habsleq1
    let h := (1/|x|) - 1
    have hhp : h > 0 := by linarith
    have hbistep :∀ n : ℕ,  1/(|x|^n) > h * n := by
      intro n
      have hxgno : -1 ≤ h := by linarith
      calc 1/(|x|^n) = (1 + h)^n := by ring
      _≥ 1 + n * h := by exact thm_8_15 n h hxgno
      _> h * n := by linarith
    have hxnbnh :∀ n : ℕ, n > 0 → |x|^n < 1/(h * n) := by
      intro n hn
      have hhnp : h * n > 0 := by
        have hn1 : (n : ℝ) ≥ 1 := by exact_mod_cast hn
        have hh1 : h > 0 := by apply hhp
        calc h * n ≥ h := by exact le_mul_of_one_le_right hh1.le hn1
        _> 0 := by apply hhp
      have hrwin : h * n < 1/(|x|^n) := by exact hbistep n
      have hbig := one_div_lt_one_div_of_lt hhnp hrwin
      rwa[one_div_one_div] at hbig
    have hconv0 : ∀ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - 0| < ε := by
      intro ε' hε'
      let N1 := Nat.ceil (1/(ε' * h)) 
      have hfracp : (1/(ε' * h)) > 0 := by positivity
      have hN1 : N1 > 0 := by positivity
      have hconvn : ∀ n : ℕ, n ≥ N1 → |a n - 0| < ε' := by
        intro n' hn'
        have hnN1 : n' > 0 := by linarith
        have heqt : a n' = x^n' := by apply haseqr
        have hhn : ∀ n : ℕ, n > 0 → 1/(h * n) > 0 := by
          intro n hn
          have hhnp : h * n > 0 := by
            have hn1 : (n : ℝ) ≥ 1 := by exact_mod_cast hn
            have hh1 : h > 0 := by apply hhp
            calc h * n ≥ h := by exact le_mul_of_one_le_right hh1.le hn1
            _> 0 := by apply hhp
          positivity
        have hhnhN : h * n' ≥ h * N1 := by 
          have h1 : 0 < h:= by apply hhp
          have h2 : (n' : ℝ) ≥ (N1 : ℝ) := by exact_mod_cast hn'
          gcongr
        have hceilineq : Nat.ceil (1/(ε' * h)) ≥ (1/(ε' * h)) := Nat.le_ceil (1/(ε' * h))
        calc |a n' - 0| = |x^n' - 0| := by rw[heqt]
        _= |x^n'| := by noncomm_ring
        _= |x|^n' := abs_pow x n'
        _< 1/(h * n') := by exact hxnbnh n' hnN1
        _≤ 1/(h * N1) := by gcongr
        _= 1/(Nat.ceil (1 / (ε' * h)) * h) := by ring
        _≤ 1/((1/(ε' * h)) * h) := by gcongr
        _= ε' := by field_simp
      exact ⟨N1, hconvn⟩
    apply hconv0

def seq_bound (a : ℕ → ℝ) : Prop := 
  ∃ b : ℝ, ∀ n : ℕ , |a n| ≤ b
def seq_bound_spec (a : ℕ → ℝ) (b : ℝ): Prop :=
  ∀ n : ℕ , |a n| ≤ b

def seq_bound_above (a : ℕ → ℝ) : Prop := 
  ∃ b : ℝ, ∀ n : ℕ , a n ≤ b
def seq_bound_above_spec (a : ℕ → ℝ) (b : ℝ): Prop :=
  ∀ n : ℕ , a n ≤ b

def seq_bound_below (a : ℕ → ℝ) : Prop := 
  ∃ b : ℝ, ∀ n : ℕ , a n ≥ b
def seq_bound_below_spec (a : ℕ → ℝ) (b : ℝ): Prop :=
  ∀ n : ℕ , a n ≥ b

theorem _at_bound_to_both (a : ℕ → ℝ) (habound : seq_bound a) : (seq_bound_above a) ∧ (seq_bound_below a) := by 
  obtain ⟨b, hb⟩ := habound
  have hbound_both :∀ n : ℕ , -b ≤ a n ∧ a n ≤ b := by
    intro n
    have hn : |a n| ≤ b := by apply hb
    rw[abs_le] at hn
    omega
  have habove1 : ∃ b : ℝ, ∀ n : ℕ, a n ≤ b := by
    use b
    intro n
    exact (hbound_both n).2
  have habove : seq_bound_above a := by assumption
  have hbelow1 : ∃ b : ℝ, ∀ n : ℕ, b ≤ a n := by
    use -b
    intro n
    exact (hbound_both n).1
  have hbelow : seq_bound_below a := by assumption
  have hboth : seq_bound_above a ∧ seq_bound_below a := ⟨habove, hbelow⟩
  apply hboth

theorem _at_both_to_bound (a : ℕ → ℝ) (hboundb : seq_bound_below a) (hbounda : seq_bound_above a) : seq_bound a := by
  obtain ⟨bb, hbb⟩ := hboundb
  obtain ⟨ba, hba⟩ := hbounda
  let b := max |bb| |ba|
  have hbound : ∀ n : ℕ, - b ≤ a n ∧ a n ≤ b := by 
    intro n
    constructor
    · have h1 : - bb ≤ |bb| := by apply neg_le_abs
      calc - b ≤ - |bb| := by simp; apply le_max_left |bb| |ba|
      _≤ bb := by linarith[h1]
      _≤ a n := by apply hbb n
    · calc a n ≤ ba := by apply hba n
      _≤ |ba| := by apply le_abs_self
      _≤ b := by apply le_max_right |bb| |ba|
  have hboundabs : ∀ n : ℕ, |a n| ≤ b := by intro n; rw[abs_le]; apply hbound
  rw[seq_bound]
  exact ⟨b, hboundabs⟩

theorem _at_both_to_bound_ineq (a : ℕ → ℝ) (lb ub : ℝ) (hboundb : ∀ n : ℕ, lb ≤ a n ∧ a n ≤ ub) : seq_bound a := by
  have h1b : seq_bound_below a := by use lb; intro n; apply (hboundb n).1
  have h1a : seq_bound_above a := by use ub; intro n; apply (hboundb n).2
  exact _at_both_to_bound a h1b h1a

def hinf (lb ub: ℝ) (a : ℕ → ℝ): Prop := ∀ N : ℕ, ∃ n : ℕ, n ≥ N ∧ (lb ≤ a n ∧ a n ≤ ub)

theorem _at_bound_inf_terms (a : ℕ → ℝ) (habound : seq_bound a) : ∃ lb ub : ℝ, hinf lb ub a := by
  obtain ⟨b, hb⟩ := habound
  have hblu : ∀ n : ℕ, - b ≤ a n ∧ a n ≤ b := by
    intro n 
    exact abs_le.mp (hb n)
  have hinfspec : hinf (-b) b a := by
    intro N
    let n := N + 1
    have hn : n ≥ N := by omega
    have hn' : n ≥ N ∧ -b ≤ a n ∧ a n ≤ b := ⟨hn, hblu n⟩
    exact ⟨n, hn'⟩
  exact ⟨-b, b, hinfspec⟩

theorem _at_bound_inf_terms_spec (a : ℕ → ℝ) (b : ℝ) (habound : seq_bound_spec a b) : hinf (-b) b a := by
  have hblu : ∀ n : ℕ, - b ≤ a n ∧ a n ≤ b := by
    intro n 
    exact abs_le.mp (habound n)
  have hinfspec : hinf (-b) b a := by
    intro N
    let n := N + 1
    have hn : n ≥ N := by omega
    have hn' : n ≥ N ∧ -b ≤ a n ∧ a n ≤ b := ⟨hn, hblu n⟩
    exact ⟨n, hn'⟩
  exact hinfspec

def seq_sup (a : ℕ → ℝ) : Prop := 
  ∃ sup : ℝ, seq_bound_above_spec a sup ∧ ∀ b : ℝ, seq_bound_above_spec a b → sup ≤ b
def seq_sup_spec (a : ℕ → ℝ) (sup : ℝ) (_hbound : seq_bound_above_spec a sup): Prop := 
  ∀ b : ℝ, seq_bound_above_spec a b → sup ≤ b

def seq_inf (a : ℕ → ℝ) : Prop := 
  ∃ inf : ℝ, seq_bound_below_spec a inf ∧ ∀ b : ℝ, seq_bound_below_spec a b → inf ≥ b
def seq_inf_spec (a : ℕ → ℝ) (inf : ℝ) (_hbound : seq_bound_below_spec a inf): Prop := 
  ∀ b : ℝ, seq_bound_below_spec a b → inf ≥ b

theorem _at_lub_property (a : ℕ → ℝ) (hbound : seq_bound_above a) : seq_sup a := by
  let S := {a n | n : ℕ}
  obtain ⟨ub, hub⟩ := hbound
  have hsetub : ∀ s : S, (s : ℝ) ≤ ub := by
    intro s
    have hexistn : ∃ n : ℕ, a n = s := by apply s.2
    obtain ⟨n, hn⟩ := hexistn
    calc (s : ℝ) = a n := by linarith[hn]
    _≤ ub := by apply hub
  have hsetbound : set_bound_above S := by
    rw[set_bound_above]
    exact ⟨ub, hsetub⟩
  have hsetsup : set_sup S := by
    apply _at_lub_Sproperty S hsetbound
  obtain ⟨sup, hsup⟩ := hsetsup
  rw[seq_sup]
  have hcond1 : seq_bound_above_spec a sup := by 
    rw[seq_bound_above_spec]
    intro n
    have haninS : a n ∈ S := by exact ⟨n, rfl⟩
    apply hsup.1 ⟨a n, haninS⟩
  have hcond2 : ∀ b : ℝ, seq_bound_above_spec a b → sup ≤ b := by
    intro b hb
    have hsetbbound : set_bound_above_spec S b := by 
      rw[set_bound_above_spec]
      intro x
      have hexistn : ∃ n : ℕ, a n = x := by apply x.2
      obtain ⟨n, hn⟩ := hexistn
      calc (x : ℝ) = a n := by linarith[hn]
      _≤ b := by apply hb
    apply hsup.2 b hsetbbound
  exact ⟨sup, ⟨hcond1, hcond2⟩⟩
  
theorem _at_glb_property (a : ℕ → ℝ) (hbound : seq_bound_below a) : seq_inf a := by
  obtain ⟨B, hb⟩ := hbound
  let b : ℕ → ℝ := (fun n ↦ - a n)
  have haneg : ∀ n : ℕ, a n ≥ B := by assumption
  have hneg :∀ n : ℕ, - a n ≤ - B := by
    intro n
    exact neg_le_neg (haneg n)
  have hsupneg : seq_sup b := by
    have hbound : seq_bound_above b := by 
      exact ⟨- B, hneg⟩
    exact _at_lub_property b hbound
  obtain ⟨sup, hsup⟩ := hsupneg
  have hboundinf : seq_bound_below_spec a (-sup) := by
    intro n 
    have h1 : b n ≤ sup := by apply hsup.left
    have h2 : - b n ≥ -sup := by exact neg_le_neg h1
    calc a n = - b n := by ring
    _≥ -sup := by apply h2
  have hgreatest : ∀ lb : ℝ, seq_bound_below_spec a lb → -sup ≥ lb := by 
    intro lb hlb
    have hlbb : ∀ n : ℕ, a n ≥ lb := by exact hlb
    have hlbnb : ∀ n : ℕ, - a n ≤ - lb := by
      intro n
      exact neg_le_neg (hlbb n)
    have hneglbb : seq_bound_above_spec b (-lb) := by assumption
    have hlbsup : sup ≤ -lb := by
      exact hsup.right (-lb) hneglbb
    have hlbsupn : - - lb ≤ - sup := by exact neg_le_neg hlbsup
    have hlbsupn1 : -sup ≥ lb := by linarith
    exact hlbsupn1  
  exact ⟨-sup , hboundinf, hgreatest⟩ 

theorem thm_8_22 (a : ℕ → ℝ) (hconv : seq_conv a) : seq_bound a := by
  obtain ⟨L, hε⟩ := hconv
  let ε' := 1
  have hεp : ε' > (0 : ℝ) := by positivity
  have hconvε : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < ε' := by exact hε ε' hεp
  obtain ⟨N1⟩ := hconvε 
  have hanL : ∀ n : ℕ, n ≥ N1 → |a n| < 1 + |L| := by
    intro n hn
    have heqan: a n = a n - L + L := by ring
    have hanlg : ∀ n : ℕ, n ≥ N1 → |a n - L| < 1 := by assumption
    have hnn1 : n ≥ N1 := by apply hn
    have hanl1 : |a n - L| < 1 := by exact hanlg n hnn1
    calc |a n| = |a n - L + L| := by rw[← heqan]
    _≤ |a n - L| + |L| := abs_add_le (a n - L) L
    _< 1 + |L| := add_lt_add_left hanl1 |L|
  let S : Finset ℝ := (Finset.range N1).image (fun n ↦ |a n|)
  let S': Finset ℝ := insert (|L| + 1) S
  have hL1inS : (|L| + 1) ∈ S' := by simp[S']
  have hanlN1inS : ∀ n : ℕ, n < N1 → |a n| ∈ S' := by
    intro n hn
    exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem (fun n => |a n|) (Finset.mem_range.mpr hn))
  let M : ℝ := S'.max' ⟨_, hL1inS⟩
  have hfineq : ∀ n : ℕ, |a n| ≤ M := by
    intro n
    have hnL1 : (|L| + 1) ≤ M := Finset.le_max' S' (|L| + 1) hL1inS
    have hnL2 : ∀ m : ℕ, m < N1 → |a m| ≤ M := by
      intro m hm
      apply Finset.le_max' S' (|a m|) (hanlN1inS m hm)
    if n < N1 then
      have hn : n < N1 := by assumption
      exact hnL2 n hn
    else
      have hn : n ≥ N1 := by omega
      have haneq1 : |a n| < 1 + |L| := by exact hanL n hn
      have haneq2 : |a n| ≤ 1 + |L| := by linarith
      calc |a n| ≤ 1 + |L| := by apply haneq2
      _= |L| + 1 := by ring
      _≤ M := by apply hnL1
  exact ⟨M, hfineq⟩

def seq_mon_incr (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, a n ≤ a (n + 1)

def seq_smon_incr (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, a n < a (n + 1)

def seq_mon_decr (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, a n ≥ a (n + 1)

def seq_smon_decr (a : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, a n > a (n + 1)

def seq_mon (a : ℕ → ℝ) : Prop :=
  seq_mon_incr a ∨ seq_mon_decr a

theorem _at_smon_to_mon_incr (a : ℕ → ℝ) (hasmon_incr : seq_smon_incr a) : seq_mon_incr a := by
  intro n
  have hsmon : a n < a (n + 1) := by exact hasmon_incr n
  linarith

theorem _at_smon_to_mon_decr (a : ℕ → ℝ) (hasmon_decr : seq_smon_decr a) : seq_mon_decr a := by
  intro n
  have hsmon : a n > a (n + 1) := by exact hasmon_decr n
  linarith

theorem _at_arbt_mon_incr (a : ℕ → ℝ) (hmincr : seq_mon_incr a) : ∀ n : ℕ, ∀ m : ℕ, n < m → a n ≤ a m := by
  intro n m hm 
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k + 1 := ⟨m - n - 1, by omega⟩
  induction k with
  |zero => apply hmincr
  |succ k' ih =>
    have hstep : a (n + k' + 1) ≤ a (n + k' + 1 + 1) := by
      apply hmincr
    have hn1 : n < n + k' + 1 := by omega
    have hn2 : a n ≤ a (n + k' + 1) := by exact ih hn1
    exact le_trans hn2 hstep

theorem _at_arbt_mon_decr (a : ℕ → ℝ) (hmdecr : seq_mon_decr a) : ∀ n : ℕ, ∀ m : ℕ, n < m → a n ≥ a m := by
  intro n m hm 
  obtain ⟨k, rfl⟩ : ∃ k, m = n + k + 1 := ⟨m - n - 1, by omega⟩
  induction k with
  |zero => apply hmdecr
  |succ k' ih =>
    have hstep : a (n + k' + 1) ≥ a (n + k' + 1 + 1) := by
      apply hmdecr 
    have hn1 : n < n + k' + 1 := by omega
    have hn2 : a n ≥ a (n + k' + 1) := by exact ih hn1
    exact ge_trans hn2 hstep

theorem thm_8_26 (a : ℕ → ℝ) (hmon : seq_mon a) (hbound: seq_bound a) : seq_conv a := by
  have hbothb : seq_bound_above a ∧ seq_bound_below a := by apply _at_bound_to_both a hbound
  obtain ⟨ub, hub⟩ := hbothb.left
  obtain ⟨lb, hlb⟩ := hbothb.right
  rcases hmon with h_incr | h_decr
  have hgoal1 : seq_conv a := by
    have habounda : seq_bound_above a := by exact ⟨ub, hub⟩
    have hasup : seq_sup a := by exact _at_lub_property a habounda
    have hconv_ex : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < ε := by
      obtain ⟨sup, hsup⟩ := hasup
      use sup
      intro ε hε
      have hexistN : ∃ N : ℕ, a N > sup - ε := by
        by_contra h
        have hforallN : ∀ N : ℕ, a N ≤ sup - ε := by
          push Not at h
          trivial
        have hsupεB : seq_bound_above_spec a (sup - ε) := by apply hforallN
        have hdsupε : sup > sup - ε := by linarith
        have hcon1 : ¬ (sup ≤ sup - ε) := not_le_of_gt hdsupε
        have hcon : sup ≤ sup - ε := hsup.2 (sup - ε) hsupεB
        exact absurd hcon hcon1
      obtain ⟨N1, hN1⟩ := hexistN
      have hN1ε : ∀ n : ℕ, n > N1 → sup - ε < a n := by
        intro n hn
        have hineq : n > N1 := by assumption
        have hanaN1 : a N1 ≤ a n := by exact _at_arbt_mon_incr a h_incr N1 n hineq
        calc sup - ε < a N1 := by apply hN1
        _≤ a n := by apply hanaN1
      have hN1εG : ∀ n : ℕ, n ≥ N1 → sup - ε < a n := by
        intro n hn
        by_cases h : n = N1
        · rw [h]
          exact hN1
        · have hnpos : n > N1 := by omega
          exact hN1ε n hnpos
      have hsupan : ∀ n : ℕ, n ≥ N1 → a n < sup + ε := by
        intro n hn
        calc a n ≤ sup := by apply hsup.left
        _< sup + ε := by linarith
      have hfin1 : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - sup| < ε := by
        use N1
        intro n hn
        rw [abs_lt]
        have hL := hN1εG n hn
        have hR := hsupan n hn
        exact ⟨by linarith, by linarith⟩
      exact hfin1
    unfold seq_conv
    exact hconv_ex
  exact hgoal1
  have hgoal2 : seq_conv a := by
    have habounda : seq_bound_below a := by exact ⟨lb, hlb⟩
    have hasup : seq_inf a := by exact _at_glb_property a habounda
    have hconv_ex : ∃ L : ℝ, ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < ε := by
      obtain ⟨inf, hinf⟩ := hasup
      use inf
      intro ε hε
      have hexistN : ∃ N : ℕ, a N < inf + ε := by
        by_contra h
        have hforallN : ∀ N : ℕ, a N ≥ inf + ε := by
          push Not at h
          trivial
        have hsupεB : seq_bound_below_spec a (inf + ε) := by apply hforallN
        have hdsupε : inf < inf + ε := by linarith
        have hcon1 : ¬ (inf ≥ inf + ε) := not_le_of_gt hdsupε
        have hcon : inf ≥ inf + ε := hinf.2 (inf + ε) hsupεB
        exact absurd hcon hcon1
      obtain ⟨N1, hN1⟩ := hexistN
      have hN1ε : ∀ n : ℕ, n > N1 → inf + ε > a n := by
        intro n hn
        have hineq : n > N1 := by assumption
        have hanaN1 : a N1 ≥ a n := by exact _at_arbt_mon_decr a h_decr N1 n hineq
        calc inf + ε > a N1 := by apply hN1
        _≥ a n := by apply hanaN1
      have hN1εG : ∀ n : ℕ, n ≥ N1 → inf + ε > a n := by
        intro n hn
        by_cases h : n = N1
        · rw [h]
          exact hN1
        · have hnpos : n > N1 := by omega
          exact hN1ε n hnpos
      have hsupan : ∀ n : ℕ, n ≥ N1 → a n > inf - ε := by
        intro n hn
        calc a n ≥ inf := by apply hinf.left
        _> inf - ε := by linarith
      have hfin1 : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - inf| < ε := by
        use N1
        intro n hn
        rw [abs_lt]
        have hL := hN1εG n hn
        have hR := hsupan n hn
        exact ⟨by linarith, by linarith⟩
      exact hfin1
    unfold seq_conv
    exact hconv_ex
  exact hgoal2

def s_scl_mul (α : ℝ) (a : ℕ → ℝ) : ℕ → ℝ := fun n ↦ α * (a n)
def s_abs (a : ℕ → ℝ) : ℕ → ℝ := fun n ↦ |a n|
def ss_add (a : ℕ → ℝ) (b : ℕ → ℝ) : ℕ → ℝ := fun n ↦ (a n) + (b n)
def ss_mul (a : ℕ → ℝ) (b : ℕ → ℝ) : ℕ → ℝ := fun n ↦ (a n) * (b n)
def s_scl_pow (k : ℕ) (a : ℕ → ℝ) : ℕ → ℝ := fun n ↦ (a n) ^ k
noncomputable def s_rec (a : ℕ → ℝ) : ℕ → ℝ := fun n ↦ (1/(a n))
def s_scl_trns (k : ℕ) (a : ℕ → ℝ) : ℕ → ℝ := fun n ↦ a (n + k)
noncomputable def s_sqrt (a : ℕ → ℝ) : ℕ → ℝ := fun n ↦ √(a n)

theorem thm_8_31a (a : ℕ → ℝ) (α L : ℝ) (hconv : seq_conv_spec a L) : seq_conv_spec (s_scl_mul α a) (α * L) := by
  if α = 0 then
    have hα : α = 0 := by assumption
    have h0 : ∀ n : ℕ, ((s_scl_mul α a) n) = α * L:= by
      intro n
      calc (s_scl_mul α a) n = α * a n := by trivial
      _= 0 * a n := by rw[hα]
      _= 0 * L := by ring
      _= α * L := by rw[hα]
    exact _at_const_seq_lim (s_scl_mul α a) (α * L) h0
  else
    have hα : α ≠ 0 := by assumption
    intro ε hε
    have hfrac : ε/|α| > 0 := by positivity
    have hεα : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < (ε/|α|) := by
      apply hconv (ε/|α|) hfrac
    obtain ⟨N1, hN1⟩ := hεα
    have hconv1 : ∀ n : ℕ, n ≥ N1 → |α * (a n) - α * L| < ε := by
      intro n hn
      have h2: |a n - L| < (ε / |α|) := by apply hN1 n hn
      calc |α * (a n) - α * L| = |α * (a n - L)| := by noncomm_ring
      _=|α| * |a n - L| := by apply abs_mul (α) (a n - L)
      _< |α| * (ε/|α|) := by gcongr
      _= ε := by exact mul_div_cancel₀ ε (abs_ne_zero.mpr hα)
    exact ⟨N1, hconv1⟩

theorem thm_8_31b (L : ℝ) (a : ℕ → ℝ) (hconv : seq_conv_spec a L) : seq_conv_spec (s_abs a) (|L|) := by
  intro ε hε
  have hexN1 : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < ε := by apply hconv ε hε
  obtain ⟨N1, hN1⟩ := hexN1
  have habsd :∀ n : ℕ, n ≥ N1 → |(|a n| - |L|)| < ε := by
    intro n hn
    calc |(|a n| - |L|)| ≤ |a n - L| := by exact abs_abs_sub_abs_le (a n) L
    _< ε := by exact hN1 n hn
  exact ⟨N1, habsd⟩

theorem thm_8_31c (A B : ℝ) (a : ℕ → ℝ) (hconva : seq_conv_spec a A) (b : ℕ → ℝ) (hconvb : seq_conv_spec b B) : seq_conv_spec (ss_add a b) (A + B) := by
  intro ε hε
  have hε2 : (ε/2) > 0 := by positivity
  have hAε : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - A| < ε/2 := by exact hconva (ε/2) hε2
  have hBε : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |b n - B| < ε/2 := by exact hconvb (ε/2) hε2
  obtain ⟨Na, hNa⟩ := hAε
  obtain ⟨Nb, hNb⟩ := hBε
  let N := max Na Nb
  have hconv: ∀ n : ℕ, n ≥ N → |(a n + b n) - (A + B)| < ε := by
    intro n hn
    have ha : n ≥ Na := by omega
    have hb : n ≥ Nb := by omega
    have ha1 : |a n - A| < ε/2 := by apply hNa n ha
    have ha1 : |b n - B| < ε/2 := by apply hNb n hb
    calc |(a n + b n) - (A + B)| = |(a n - A) + (b n - B)| := by noncomm_ring
    _≤ |a n - A| + |b n - B| := by apply abs_add_le (a n - A) (b n - B)
    _< (ε/2) + (ε/2) := by gcongr
    _= ε := by ring
  exact ⟨N, hconv⟩

theorem thm_8_31d (A B : ℝ) (a : ℕ → ℝ) (hconva : seq_conv_spec a A) (b : ℕ → ℝ) (hconvb : seq_conv_spec b B) : seq_conv_spec (ss_mul a b) (A * B) := by
  have hconvGB : seq_conv b := by exact ⟨B, hconvb⟩ 
  have hboundB : seq_bound b := by apply thm_8_22 b hconvGB
  obtain ⟨M1, hM1⟩ := hboundB
  intro ε hε
  have hMp : M1 ≥ 0 := by
    have h0 : ∀ n : ℕ, |b n| ≥ 0 := by
      intro n
      apply abs_nonneg
    have h1 : ∀ n : ℕ, |b n| ≤ M1 := by
      intro n
      apply hM1 n
    have hb0 : |b 0| ≥ 0 := h0 0
    have hbM : |b 0| ≤ M1 := h1 0
    linarith
  let M := M1 + 1
  have hM : ∀ n : ℕ, |b n| ≤ M := by 
    intro n
    have hmM : M1 ≤ M := by linarith
    calc |b n| ≤ M1 := by apply hM1 n
    _≤ M := by apply hmM
  have hMg0 : 0 < M := by linarith
  have hεM : (ε/(2 * M)) > 0 := by positivity
  have hNa : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - A| < (ε/(2 * M)) := by apply hconva (ε/(2 * M)) hεM
  obtain ⟨Na, hNa⟩ := hNa
  have hεA : (ε/(2 * |A| + 1)) > 0 := by positivity
  have hNb : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |b n - B| < (ε/(2 * |A| + 1)) := by apply hconvb (ε/(2 * |A| + 1)) hεA
  obtain ⟨Nb, hNb⟩ := hNb
  let N := max Na Nb
  have hstep1 : ∀ n : ℕ, n ≥ N → |a n * b n - A * b n| < ε/2 := by
    intro n hn
    if b n = 0 then 
      have hb0t : b n = 0 := by trivial
      have h0 : a n * b n - A * b n = 0 := by
        rw[hb0t]
        ring
      calc |a n * b n - A * b n| = |0| := by rw[h0]
      _< ε/2 := by positivity
    else
      have hbn0 : b n ≠ 0 := by assumption
      have habsb : |b n| > 0 := by positivity
      have hNamax : n ≥ Na := by omega
      have hNbmax : n ≥ Nb := by omega
      have hNaloc : |a n - A| < (ε/(2 * M)) := by apply hNa n hNamax
      have h1 : |b n| ≤ M := by apply hM n
      have hMp : 0 < M := by
        calc 0 < |b n| := by apply habsb
        _≤ M := by apply h1
      calc |(a n * b n) - (A * b n)| = |(b n * a n) - (b n * A)| := by congr 1; ring
      _= |b n * (a n - A)| := by congr 1; ring
      _= |b n| * |a n - A| := by apply abs_mul
      _< |b n| * (ε/(2 * M)) := by gcongr 
      _≤ M * (ε/ (2 * M)) := by gcongr
      _= ε/2 := by field_simp
  have hstep2 :∀ n : ℕ, n ≥ N → |A * b n - A * B| < ε/2 := by
    intro n hn
    if A = 0 then
      have hA0t : A = 0 := by trivial
      have habab : A * b n - A * B = 0 := by 
        rw[hA0t]
        ring
      calc |A * b n - A * B| = |0| := by rw[habab]
      _< ε/2 := by positivity
    else
      have hA : A ≠ 0 := by assumption
      have haA : 0 < |A| := by positivity
      have hNamax : n ≥ Na := by omega
      have hNbmax : n ≥ Nb := by omega
      have hbε : |b n - B| < (ε / (2 * |A| + 1)) := by apply hNb n hNbmax
      have hfracp : (2 * |A| + 1) > (2 * |A|) := by linarith
      calc |A * b n - A * B| = |A * (b n - B)| := by congr 1; ring
      _= |A| * |b n - B| := by apply abs_mul
      _< |A| * (ε / (2 * |A| + 1)) := by gcongr
      _< |A| * (ε / (2 * |A|)) := by gcongr
      _= ε/2 := by field_simp
  have hfin : ∀ n : ℕ, n ≥ N → |a n * b n - A * B| < ε := by
    intro n hn
    have h1 : |a n * b n - A * b n| < ε/2 := by exact hstep1 n hn
    have h2 : |A * b n - A * B| < ε/2 := by exact hstep2 n hn
    calc |a n * b n - A * B| ≤ |a n * b n - A * b n| + |A * b n - A * B| := by apply abs_sub_le
    _< ε/2 + ε/2 := by gcongr
    _= ε := by ring
  exact ⟨N, hfin⟩

theorem thm_8_31e (a : ℕ → ℝ) (L : ℝ) (k : ℕ) (hconv : seq_conv_spec a L) : seq_conv_spec (s_scl_pow k a) (L ^ k) := by 
  induction k with
  | zero => 
    let k := 0
    intro ε hε
    let N' := 0
    have hin0 : ∀ n : ℕ, n ≥ N' → |(a n)^k - L^k| < ε := by
      intro n hn
      have han : (a n) ^ k = 1 := by ring
      have hL : L^k = 1 := by ring
      have h1 : |(a n)^k - L^k| < ε := by
        calc |(a n)^k - L^k| = |1 - 1| := by congr 1
        _= |0| := by congr 1; ring
        _= 0 := by rfl
        _< ε := by positivity
      apply h1
    exact ⟨N', hin0⟩
  | succ k' ih => 
    have hpow1 : s_scl_pow (k' + 1) a = ss_mul (s_scl_pow k' a) a := by trivial
    have hpow2 : ss_mul (s_scl_pow k' a) a = ss_mul a (s_scl_pow k' a) := by
      funext n
      simp [ss_mul, mul_comm]
    have hpow3 : s_scl_pow (k' + 1) a = ss_mul a (s_scl_pow k' a) := by apply hpow2
    let L2 := L ^ k'
    have hconk : seq_conv_spec (s_scl_pow k' a) L2 := by apply ih
    have hlimit : L ^ (k' + 1) = L * L2:= by ring
    rw[hlimit]
    rw[hpow3]
    exact thm_8_31d L L2 a hconv (s_scl_pow k' a) hconk

theorem thm_8_31f (a : ℕ → ℝ) (L : ℝ) (hconv : seq_conv_spec a L) (hseq_nz : ∀ n : ℕ, a n ≠ 0) (hlim_nz : L ≠ 0): seq_conv_spec (s_rec a) (1/L) := by 
  have hLp : 0 < |L|/2 := by positivity
  have hexistN : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < |L|/2 := by apply hconv (|L|/2) hLp
  obtain ⟨N1, hN1⟩ := hexistN 
  have hLbn : ∀ n : ℕ, n ≥ N1 → |L| - |a n| < |L|/2 := by
    intro n hn
    calc (|L| - |a n|) ≤ |(|L| - |a n|)| := by apply le_abs_self (|L| - |a n|)
    _≤ |L - a n| := by apply abs_abs_sub_abs_le_abs_sub L (a n)
    _= |a n - L| := by apply abs_sub_comm
    _< |L| / 2 := by apply hN1 n hn
  have hgrnty : ∀ n : ℕ, n ≥ N1 → |a n| ≥ |L|/2 := by 
    intro n hn
    have habove : |L| - |a n| < |L|/2 := by exact hLbn n hn
    calc |a n| = |L| + |a n| - |L| := by ring
    _= |L| - (|L| - |a n|) := by ring
    _≥ |L| - |L|/2 := by gcongr
    _= |L|/2 := by ring
  intro ε hε
  have hpos : (ε * |L| ^ 2)/2 > 0 := by positivity
  have hexistN2 : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < (ε * |L| ^ 2)/2 := by apply hconv ((ε * |L|^2)/2) hpos
  obtain ⟨N2, hN2⟩ := hexistN2
  let N := max N1 N2
  have hfinc :∀ n : ℕ, n ≥ N → |(1/(a n)) - (1/L)| < ε := by
    intro n hn
    have h1 : a n ≠ 0 := by apply hseq_nz
    have h2 : 0 < |a n| := by positivity
    have hpn0 : 0 < |a n| * |L| := by positivity
    have hNs : n ≥ N2 := by omega
    have hNf : n ≥ N1 := by omega
    have hp1 : |a n - L| < (ε * |L| ^ 2)/2 := by apply hN2 n hNs
    have hr: |a n| ≥ |L|/2 := by apply hgrnty n hNf
    calc |(1/a n) - (1/L)| = |(L - a n)/(a n * L)| := by congr 1; field_simp [hseq_nz n, hlim_nz]
    _= |L - a n|/|a n * L| := by apply abs_div
    _= |a n - L|/|a n * L| := by rw[←abs_sub_comm (a n) L]
    _= |a n - L|/(|a n| * |L|) := by rw[abs_mul (a n) L]
    _< ((ε * |L| ^ 2) / 2)/(|a n| * |L|) := by gcongr
    _≤ ((ε * |L| ^ 2) / 2) / ((|L| / 2) * |L|) := by gcongr
    _= ε := by field_simp
  exact ⟨N, hfinc⟩

theorem thm_8_31g (a : ℕ → ℝ) (L : ℝ) (k : ℕ) (hconv : seq_conv_spec a L) : seq_conv_spec (s_scl_trns k a) (L) := by 
  intro ε hε
  have hexistN : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < ε := hconv ε hε
  obtain ⟨N1, hN1⟩ := hexistN
  let N := max N1 k
  have hconvK : ∀ n : ℕ, n ≥ N → |a n - L| < ε := by
    intro n hn
    have hn1 : n ≥ N1 := by omega
    apply hN1 n hn1
  have h1 : ∀ n : ℕ, n ≥ N → |s_scl_trns k a n - L| < ε := by
    intro n hn
    calc |s_scl_trns k a n - L| = |a (n + k) - L| := by rfl
    _< ε := hconvK (n + k) (by omega)
  exact ⟨N, h1⟩

theorem thm_8_31h (a : ℕ → ℝ) (L : ℝ) (hconv : seq_conv_spec a L) (hseq_nz : ∀ n : ℕ, a n ≥ 0) : seq_conv_spec (s_sqrt a) (√L) := by 
  have hconvG : seq_conv a := by exact ⟨L, hconv⟩
  have hbound : seq_bound a := by apply thm_8_22 a hconvG
  obtain ⟨b, hb⟩ := hbound
  have habineq : 0 ≤ b := by 
    have h0 : ∀ n : ℕ, a n ≥ 0 := by apply hseq_nz
    have h1 : ∀ n : ℕ, |a n| ≤ b := by apply hb
    have h2 : ∀ n : ℕ, 0 ≤ |a n| := by 
      intro n
      apply abs_nonneg a n
    have hb0 : |a 0| ≥ 0 := h2 0
    have hbM : |a 0| ≤ b := h1 0
    linarith
  have hanint : ∀ n : ℕ, 0 ≤ a n ∧ a n ≤ b := by
    have hbb : ∀ n : ℕ, a n ≤ b := by
      intro n
      apply le_trans (le_abs_self a n) (hb n)
    have haa : ∀ n : ℕ, 0 ≤ a n := by omega
    intro n
    exact ⟨haa n, hbb n⟩
  have hLpos : 0 ≤ L ∧ L ≤ b := by exact thm_8_13 0 b L habineq a hconv hanint
  if L = 0 then
    intro ε hε
    have hsqrtε : ε^2 > 0 := by positivity
    have hexistN : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < ε^2 := by apply hconv (ε^2) hsqrtε
    obtain ⟨N1, hN1⟩ := hexistN
    have h1 : ∀n : ℕ, n ≥ N1 → a n < ε^2 := by
      intro n hn
      have hc : |a n - L| < ε^2 := by apply hN1 n hn
      have hL : L = 0 := by assumption
      have hLan : a n + 0 = a n - L := by linarith
      have hanp : a n ≥ 0 := by apply hseq_nz n
      calc a n = |a n| := (abs_of_nonneg hanp).symm
      _= |a n + 0| := by congr 1; ring
      _= |a n - L| := by congr 1
      _< ε^2 := by apply hc
    have h2 : ∀ n : ℕ, n ≥ N1 → √(a n) < ε := by
      intro n hn
      have hanp : 0 ≤ a n:= by apply hseq_nz n
      have heq:  √(a n) < √(ε^2) := Real.sqrt_lt_sqrt (hanp) (h1 n hn)
      have hε1 : 0 ≤ ε := by linarith
      calc √(a n) < √(ε^2) := by apply heq
      _= ε := Real.sqrt_sq hε1
    have h3 : ∀ n : ℕ, n ≥ N1 → |√(a n) - √L| < ε := by
      intro n hn
      have hL : L = 0 := by assumption
      have hsqrtL : √L = 0 := by simp[hL]
      have hsqrta : √(a n) < ε := by apply h2 n hn
      have han : 0 ≤ √(a n) := by positivity
      calc |√(a n) - √L| = |√(a n) - 0| := by congr 1; linarith
      _= |√(a n)| := by congr 1; ring
      _= √(a n) := by apply abs_of_nonneg han
      _< ε := by apply hsqrta
    exact ⟨N1, h3⟩ 
  else
    have hln0 : L ≠ 0:= by omega
    have hlpos : L ≥ 0 := by apply hLpos.left
    have han0 :∀ n : ℕ, 0 ≤ a n := by apply hseq_nz
    have hnumrat :∀ n : ℕ, √(a n) - √(L) = (a n - L)/(√(a n) + √(L)) := by
      intro n
      have han01 : 0 ≤ a n := by apply han0 n
      calc √(a n) - √(L) = (√(a n) - √(L))*(√(a n) + √(L))/(√(a n) + √(L)) := by field_simp
      _= (√(a n) ^ 2 - √(L) ^ 2) / (√(a n) + √(L)) := by ring
      _= (a n - L) / (√(a n) + √(L)) := by rw [Real.sq_sqrt han01, Real.sq_sqrt hlpos]
    intro ε hε
    have hεLp : ε * √L > 0 := by positivity
    have hNex : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < ε * √L := by apply hconv (ε * √L) hεLp
    obtain ⟨N1, hN1⟩ := hNex
    have hfin : ∀ n : ℕ, n ≥ N1 → |√(a n) - √(L)| < ε := by
      intro n hn
      have hN1loc : |a n - L| < ε * √L := by apply hN1 n hn
      have hposanL : √(a n) + √(L) > 0 := by positivity
      have hsqrtap : 0 ≤ √(a n) := by apply Real.sqrt_nonneg
      have hanw : √L ≤ √ L + √(a n) := by apply le_add_of_nonneg_right hsqrtap
      calc |√(a n) - √(L)| = |(a n - L) / (√(a n) + √(L))| := by congr 1; apply hnumrat
      _= |(a n - L)|/|√(a n) + √(L)| := by apply abs_div
      _< (ε * √L) / |√(a n) + √(L)| := by gcongr
      _= (ε * √L) / (√(a n) + √(L)) := by rw[abs_of_pos hposanL]
      _= (ε * √L) / (√L + √(a n)) := by ring
      _≤ (ε * √L) / (√L) := by gcongr
      _= ε := by field_simp
    exact ⟨N1, hfin⟩

theorem thm_8_38 (L : ℝ) (a b c: ℕ → ℝ) (hconvA : seq_conv_spec a L) (hconvB : seq_conv_spec b L) (hbound : ∀ n : ℕ, a n ≤ c n ∧ c n ≤ b n) : seq_conv_spec c L := by
  intro ε hε
  have hexistN1 : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < ε := by apply  hconvA ε hε
  obtain ⟨N1, hN1⟩ := hexistN1
  have hexistN2 : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |b n - L| < ε := by apply  hconvB ε hε
  obtain ⟨N2, hN2⟩ := hexistN2
  let N := max N1 N2
  have hanL : ∀ n : ℕ, n ≥ N → L - a n < ε := by
    intro n hn
    have hn1 : n ≥ N1 := by omega
    calc L - a n ≤ |L - a n| := by apply le_abs_self
    _= |a n - L| := by apply abs_sub_comm
    _< ε := by apply hN1 n hn1
  have hanineq1 : ∀ n : ℕ, n ≥ N → L - ε < c n := by
    intro n hn
    calc L - ε < a n := by linarith [hanL n hn]
    _≤ c n := by apply (hbound n).left
  have hbnL : ∀ n : ℕ, n ≥ N → b n - L < ε := by
    intro n hn
    have hn2 : n ≥ N2 := by omega
    calc b n - L  ≤ |b n - L| := by apply le_abs_self
    _< ε := by apply hN2 n hn2
  have hanineq2 : ∀ n : ℕ, n ≥ N → c n < L + ε := by
    intro n hn
    calc c n ≤ b n := by apply (hbound n).right
    _< L + ε := by linarith [hbnL n hn]
  have hfin0 : ∀ n : ℕ, n ≥ N → - ε < c n - L ∧ c n - L < ε := by
    intro n hn
    have h1 : - ε < c n - L := by linarith[hanineq1 n hn]
    have h2 : c n - L < ε := by linarith[hanineq2 n hn]
    exact ⟨h1, h2⟩
  have hfin : ∀ n : ℕ, n ≥ N → |c n - L| < ε := by
    intro n hn
    rw[abs_lt]
    exact hfin0 n hn
  exact ⟨N, hfin⟩

theorem thm_8_42 (L : ℝ) (a b c : ℕ → ℝ) (N0 : ℕ) (hconvA : seq_conv_spec a L) (hconvB : seq_conv_spec b L) (hbound: ∀ n : ℕ, n ≥ N0 → a n ≤ c n ∧ c n ≤ b n): seq_conv_spec c L := by
  let a': ℕ → ℝ := (fun n ↦ if n ≥ N0 then a n else c n)
  let b': ℕ → ℝ := (fun n ↦ if n ≥ N0 then b n else c n)
  have haa' : ∀ n : ℕ, n ≥ N0 → a n = a' n := by
    intro n hn
    simp [a', hn]
  have hbb' : ∀ n : ℕ, n ≥ N0 → b n = b' n := by
    intro n hn
    simp [b', hn]
  have hLa0 : seq_conv_spec a L ↔ seq_conv_spec a' L := by exact thm_8_12 a a' N0 L haa'
  have hLa' : seq_conv_spec a' L := by 
    simp[hconvA] at hLa0
    exact hLa0
  have hLb0 : seq_conv_spec b L ↔ seq_conv_spec b' L := by exact thm_8_12 b b' N0 L hbb'
  have hLb' : seq_conv_spec b' L := by 
    simp[hconvB] at hLb0
    exact hLb0
  have hac : ∀ n : ℕ, a' n ≤ c n := by
    have hacl : ∀ n : ℕ, n < N0 → a' n ≤ c n := by
      intro n hn
      have hn1 : ¬(n ≥ N0) := by omega
      simp [a', hn1]
    have hacg : ∀ n : ℕ, n ≥ N0 → a' n ≤ c n := by
      intro n hn
      simp [a', hn]
      apply (hbound n hn).left
    intro n
    rcases lt_or_ge n N0 with hn | hn
    · exact hacl n hn
    · exact hacg n hn
  have hbc : ∀ n : ℕ, c n ≤ b' n := by
    have hbcl : ∀ n : ℕ, n < N0 → c n ≤ b' n := by
      intro n hn
      have hn1 : ¬(n ≥ N0) := by omega
      simp [b', hn1]
    have hbcg : ∀ n : ℕ, n ≥ N0 → c n ≤ b' n := by
      intro n hn
      simp [b', hn]
      apply (hbound n hn).right
    intro n
    rcases lt_or_ge n N0 with hn | hn
    · exact hbcl n hn
    · exact hbcg n hn
  have hfin : ∀ n : ℕ, a' n ≤ c n ∧ c n ≤ b' n := by 
    intro n
    exact ⟨hac n, hbc n⟩
  exact thm_8_38 L a' b' c hLa' hLb' hfin


def seq_nat_smon (b : ℕ → ℕ) : Prop := ∀ n : ℕ, b n < b (n + 1)
def s_subseq (a : ℕ → ℝ) (b : ℕ → ℕ) (_hsmon : seq_nat_smon b) : ℕ → ℝ :=
  (fun n ↦ (a (b n)))

theorem thm_8_45 (L : ℝ) (a : ℕ → ℝ) (b : ℕ → ℕ) (hsmon : seq_nat_smon b) (hconv : seq_conv_spec a L) : seq_conv_spec (s_subseq a b hsmon) L := by 
  intro ε hε
  have hexistN : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |a n - L| < ε := by apply hconv ε hε
  obtain ⟨N1, hN1⟩ := hexistN
  have hkineq : ∀ k : ℕ, b k ≥ k := by
    intro k
    induction k with
    | zero => 
      have h0 : b 0 ≥ 0 := by omega
      apply h0
    | succ k' ih =>
      have hk' : b k' ≥ k' := by apply ih
      calc b (k' + 1) ≥ b k' + 1 := by linarith[hsmon k']
      _≥ ((k' : ℕ) + 1) := by linarith
      _= (k' + 1 : ℕ) := by push_cast; ring
  have h1 : ∀ n : ℕ, n ≥ N1 → b n ≥ N1 := by
    intro n hn
    calc b n ≥ n := by apply hkineq n
    _≥ N1 := by trivial
  have h2 : ∀ n : ℕ, n ≥ N1 → |s_subseq a b hsmon n - L| < ε := by
    intro n hn
    have hbn : b n ≥ N1 := by apply h1 n hn
    have hsub : |a (b n) - L| < ε := by apply hN1 (b n) hbn
    trivial
  exact ⟨N1, h2⟩

theorem thm_8_47 (a : ℕ → ℝ) (hbound : seq_bound a) : ∃ (b : ℕ → ℕ) (hb : seq_nat_smon b) , seq_conv (s_subseq a b hb) := by
  have hexistM : ∃ b : ℝ, ∀ n : ℕ, |a n| ≤ b := by apply hbound
  obtain ⟨M, hM⟩ := hexistM
  let s1 := -M
  let t1 := M
  have hst : t1 - s1 = 2 * M := by linarith
  have haMineq : 0 ≤ M := by 
    have h1 : ∀ n : ℕ, |a n| ≤ M := by apply hM
    have h2 : ∀ n : ℕ, 0 ≤ |a n| := by 
      intro n
      apply abs_nonneg a n
    have hb0 : |a 0| ≥ 0 := h2 0
    have hbM : |a 0| ≤ M := h1 0
    linarith
  let st : ℕ → ℝ × ℝ := fun n =>
  Nat.rec (motive := fun _ => ℝ × ℝ) (s1, t1)
    (fun _ p =>
      let m := (p.2 + p.1) / 2
      if hinf p.1 m a then (p.1, m) else (m, p.2)) n
  let s : ℕ → ℝ := (fun n ↦ (st n).1)
  let t : ℕ → ℝ := (fun n ↦ (st n).2)
  have hstineq : ∀ n : ℕ, s n ≤ t n := by
    intro n
    induction n with
    |zero => 
      have hs1 : s 0 = -M := by
        calc s 0 = (st 0).1 := by trivial
        _= s1 := by trivial
        _= -M := by trivial
      have hs1 : t 0 = M := by
        calc t 0 = (st 0).2 := by trivial
        _= t1 := by trivial
        _= M := by trivial
      have hM1 : 0 ≤ M := by apply haMineq
      calc s 0 = -M := by linarith
      _≤ M := by linarith
      _= t 0 := by linarith
    |succ n' ih => 
      have hn' : s n' ≤ t n' := by assumption
      have hsn' : s n' = (st n').1 := by trivial
      have htn' : t n' = (st n').2 := by trivial
      have hssucc : ((st (n' + 1)).1 = (st n').1 ∧ 
      (st (n' + 1)).2 = ((st n').1 + (st n').2)/2)
      ∨ (st (n' + 1)).1 = ((st n').1 + (st n').2)/2 ∧ (st (n' + 1)).2 = (st n').2 := by
        have hife : st (n' + 1) =
          if hinf (st n').1 (((st n').2 + (st n').1) / 2) a
          then ((st n').1, ((st n').2 + (st n').1) / 2)
          else (((st n').2 + (st n').1) / 2, (st n').2) := by simp only [st]
        rw [hife]
        by_cases h : hinf (st n').1 (((st n').2 + (st n').1) / 2) a
        · left; rw [ite_eq_left h]; ring_nf; trivial
        · right; rw [ite_eq_right h]; dsimp only; ring_nf; trivial
      rcases hssucc with hl | hr
      · have hhl1 : (st (n' + 1)).1 = (st n').1 := by apply hl.left
        have hhl2 : (st (n' + 1)).2 = ((st n').1 + (st n').2)/2 := by apply hl.right
        have h1 : (st (n' + 1)).1 = s n' := by omega
        have h2 : (st (n' + 1)).2 = t (n' + 1) := by trivial
        have ht' : t (n' + 1) = (s n' + t n')/2 := by trivial
        calc s (n' + 1) = (st (n' + 1)).1 := by trivial
        _= s n' := by apply h1
        _= (s n' + s n')/2 := by field_simp; ring
        _≤ (s n' + t n')/2 := by linarith
        _= t (n' + 1) := by linarith
      · have hhl1 : (st (n' + 1)).1 = ((st n').1 + (st n').2)/2 := by apply hr.left
        have hhl2 : (st (n' + 1)).2 = (st n').2:= by apply hr.right
        have h1 : (st (n' + 1)).1 = (s n' + t n')/2 := by omega
        have h2 : (st (n' + 1)).2 = t (n' + 1) := by trivial
        have ht' : t (n' + 1) = t n' := by trivial
        calc s (n' + 1) = (st (n' + 1)).1 := by trivial
        _= (s n' + t n')/2 := by linarith
        _≤ (t n' + t n')/2 := by linarith
        _= t n' := by field_simp; ring
        _= t (n' + 1) := by linarith
  have hstdiff : ∀ n : ℕ, (t n - s n) = 2^((2 - n - 1) : ℤ) * M := by
    intro n
    induction n with
    |zero => 
      have hs1 : s 0 = -M := by
        calc s 0 = (st 0).1 := by trivial
        _= s1 := by trivial
        _= -M := by trivial
      have hs1 : t 0 = M := by
        calc t 0 = (st 0).2 := by trivial
        _= t1 := by trivial
        _= M := by trivial
      if 0 = M then
        have hM : 0 = M := by assumption
        calc t 0 - s 0 = M + M := by linarith 
        _= 0 := by linarith
        _= 2^(2 - 0 - 1) * 0 := by linarith
        _= 2^(2 - 0 - 1) * M := by rw[hM]
      else 
        have hM : 0 ≠ M := by omega
        calc t 0 - s 0 = 2 * M := by linarith
        _= 2 ^ 1 * M := by ring
        _= 2 ^ (2 - 0 - 1) * M := by ring 
    |succ n' ih => 
      have hn' : (t n' - s n') = 2^((2 - n' - 1) : ℤ)  * M := by assumption
      have hsn' : s n' = (st n').1 := by trivial
      have htn' : t n' = (st n').2 := by trivial
      have hssucc : ((st (n' + 1)).1 = (st n').1 ∧ 
      (st (n' + 1)).2 = ((st n').1 + (st n').2)/2)
      ∨ (st (n' + 1)).1 = ((st n').1 + (st n').2)/2 ∧ (st (n' + 1)).2 = (st n').2 := by
        have hife : st (n' + 1) =
          if hinf (st n').1 (((st n').2 + (st n').1) / 2) a
          then ((st n').1, ((st n').2 + (st n').1) / 2)
          else (((st n').2 + (st n').1) / 2, (st n').2) := by simp only [st]
        rw [hife]
        by_cases h : hinf (st n').1 (((st n').2 + (st n').1) / 2) a
        · left; rw [ite_eq_left h]; ring_nf; trivial
        · right; rw [ite_eq_right h]; dsimp only; ring_nf; trivial
      have he1 : (2 : ℝ) ^ ((2 - n' - 1) : ℤ) = 2 ^ (-(n' : ℤ)) * 2 := by
        rw [show ((2 - n' - 1) : ℤ) = -(n' : ℤ) + 1 by ring, zpow_add₀ two_ne_zero, zpow_one]
      have he2 : (2 : ℝ) ^ ((2 - (n' + 1) - 1) : ℤ) = 2 ^ (-(n' : ℤ)) := by
        rw [show ((2 - (n' + 1) - 1) : ℤ) = -(n' : ℤ) by ring]
      rcases hssucc with hl | hr
      · have hhl1 : (st (n' + 1)).1 = (st n').1 := by apply hl.left
        have hhl2 : (st (n' + 1)).2 = ((st n').1 + (st n').2)/2 := by apply hl.right
        have h1 : (st (n' + 1)).1 = s n' := by omega
        have h2 : (st (n' + 1)).2 = t (n' + 1) := by trivial
        have ht' : t (n' + 1) = (s n' + t n')/2 := by trivial
        calc t (n' + 1) - s (n' + 1) = (s n' + t n')/2 - s n' := by linarith
        _= (t n' - s n')/2 := by field_simp; ring
        _= (2 ^ ((2 - n' - 1) : ℤ) * M) / 2 := by linarith
        _= (2 ^ ((2 - (n' + 1) - 1) : ℤ) * M) := by rw [he1, he2]; ring
      · have hhl1 : (st (n' + 1)).1 = ((st n').1 + (st n').2)/2 := by apply hr.left
        have hhl2 : (st (n' + 1)).2 = (st n').2:= by apply hr.right
        have h1 : (st (n' + 1)).1 = (s n' + t n')/2 := by omega
        have h2 : (st (n' + 1)).2 = t (n' + 1) := by trivial
        have ht' : t (n' + 1) = t n' := by trivial
        calc t (n' + 1) - s (n' + 1) = t n' - (t n' + s n')/2 := by linarith
        _= (t n' - s n')/2 := by linarith
        _= (2 ^ ((2 - n' - 1) : ℤ) * M) / 2 := by linarith
        _= (2 ^ ((2 - (n' + 1) - 1) : ℤ) * M) := by rw [he1, he2]; ring
  let seq_M : ℕ → ℝ := (fun n ↦ 2 ^ ((2 - n - 1) : ℤ) * M)
  have hMconv : seq_conv_spec seq_M 0 := by
    intro ε hε
    if 0 = M then
      have hconst : ∀ n : ℕ, seq_M n = 0 := by 
        intro n
        have hM0 : M = 0 := by linarith
        calc seq_M n = 2 ^ ((2 - n - 1) : ℤ) * M := by trivial
        _= 2 ^ ((2 - n - 1) : ℤ) * 0 := by rw[hM0]
        _= 0 := by ring
      let N1 := 0
      have hN1 : ∀ n : ℕ, n ≥ 0 → |seq_M n - 0| < ε := by
        intro n hn
        calc |seq_M n - 0| = |seq_M n| := by congr 1; ring
        _= |0| := by congr 1; rw[hconst n]
        _= 0 := by apply abs_zero
        _< ε := by apply hε
      exact ⟨N1, hN1⟩
    else 
      let N1 := Nat.ceil (2 - Real.logb 2 (ε / M))
      have hN1 : ∀ n : ℕ, n ≥ N1 → |seq_M n - 0| < ε := by
        intro n hn
        have hn1 : n ≥ Nat.ceil (2 - Real.logb 2 (ε / M)) := by apply hn
        have hn2 : n ≥ 2 - Real.logb 2 (ε / M) := by 
          calc n ≥ (Nat.ceil (2 -Real.logb 2 (ε / M)) : ℝ) := by exact_mod_cast hn1
          _≥ 2 - Real.logb 2 (ε / M) := by exact Nat.le_ceil (2 - Real.logb 2 (ε / M))
        have hn3 : 2 - n ≤ Real.logb 2 (ε / M) := by linarith
        have h1 : 0 < ε / M := by positivity
        have h2 : ¬(2 = 1):= by trivial
        have hpos : seq_M n > 0 := by positivity
        calc |seq_M n - 0| = |seq_M n| := by congr 1; ring
        _= seq_M n := by apply abs_of_pos hpos
        _= 2 ^ ((2 - n - 1) : ℤ) * M := by trivial
        _= 2 ^ ((2 - n - 1) : ℝ) * M := by rw [← Real.rpow_intCast]; push_cast; ring_nf
        _≤ 2 ^ (Real.logb 2 (ε / M) - 1) * M := by gcongr; linarith
        _< 2 ^ (Real.logb 2 (ε / M)) * M := by gcongr; norm_num
        _= (ε / M) * M := by rw [Real.rpow_logb (by norm_num) (by norm_num) h1]
        _= ε := by field_simp
      exact ⟨N1, hN1⟩
  have htMineq : ∀ n : ℕ, t n ≤ M := by
    intro n
    induction n with
    |zero => trivial
    |succ n' ih =>
      have hht : (st (n' + 1)).2 = ((st n').1 + (st n').2)/2 ∨ (st (n' + 1)).2 = (st n').2 := by
          have hife : st (n' + 1) =
            if hinf (st n').1 (((st n').2 + (st n').1) / 2) a
            then ((st n').1, ((st n').2 + (st n').1) / 2)
            else (((st n').2 + (st n').1) / 2, (st n').2) := by simp only [st]
          rw [hife]
          by_cases h : hinf (st n').1 (((st n').2 + (st n').1) / 2) a
          · left; rw [ite_eq_left h]; ring_nf
          · right; rw [ite_eq_right h]
      have h1 : t (n' + 1) = (st (n' + 1)).2 := by trivial
      have h2 : t n' = (st (n')).2 := by trivial
      have h3 : s n' = (st n').1 := by trivial
      have htt1 : t (n' + 1) = (t n' + s n') / 2 ∨ t (n' + 1) = t n' := by
        rw [h1, h2, h3]
        rcases hht with hl | hr
        · left; linarith
        · right; exact hr    
      rcases htt1 with hl | hr
      · calc t (n' + 1) = (t n' + s n')/2 := by apply hl
        _≤ (t n' + t n')/2 := by linarith[hstineq n']
        _= t n' := by field_simp; ring
        _≤ M := by apply ih
      · linarith 
  have hsMineq : ∀ n : ℕ, s n ≤ M := by 
    intro n
    apply le_trans (hstineq n) (htMineq n)
  have hsnMineq : ∀ n : ℕ, -M ≤ s n := by
    intro n
    induction n with
    |zero => trivial
    |succ n' ih =>
      have hht : (st (n' + 1)).1 = (st n').1 ∨ (st (n' + 1)).1 = ((st n').1 + (st n').2)/2 := by
          have hife : st (n' + 1) =
            if hinf (st n').1 (((st n').2 + (st n').1) / 2) a
            then ((st n').1, ((st n').2 + (st n').1) / 2)
            else (((st n').2 + (st n').1) / 2, (st n').2) := by simp only [st]
          rw [hife]
          by_cases h : hinf (st n').1 (((st n').2 + (st n').1) / 2) a
          · left; rw [ite_eq_left h]
          · right; rw [ite_eq_right h]; dsimp only; ring_nf
      have h1 : s (n' + 1) = (st (n' + 1)).1 := by trivial
      have h2 : t n' = (st (n')).2 := by trivial
      have h3 : s n' = (st n').1 := by trivial
      have htt1 : s (n' + 1) = s n' ∨ s (n' + 1) = (s n' + t n') / 2 := by
        rw [h1, h2, h3]
        rcases hht with hl | hr
        · left; linarith
        · right; exact hr
      rcases htt1 with hl | hr
      · linarith
      · calc s (n' + 1) = (s n' + t n')/2 := by apply hr
        _≥ (s n' + s n')/2 := by linarith[hstineq n']
        _= s n' := by field_simp; ring
        _≥ -M := by apply ih
  have hsbound : seq_bound s := by
    have h3 : ∀ n : ℕ, |s n| ≤ M := by 
      intro n
      have h1 : -M ≤ s n := by apply hsnMineq
      have h2 : s n ≤ M := by apply hsMineq
      apply abs_le.mpr ⟨h1, h2⟩
    exact ⟨M, h3⟩
  have hmonsincr : seq_mon_incr s := by
    intro n'
    have hs1 : s n' = (st n').1 := by trivial
    have hs2 : s (n' + 1) = (st (n' + 1)).1 := by trivial
    have hs3 : t n' = (st n').2 := by trivial
    have hssucc : (st (n' + 1)).1 = (st n').1 ∨ (st (n' + 1)).1 = ((st n').1 + (st n').2)/2 := by
        have hife : st (n' + 1) =
          if hinf (st n').1 (((st n').2 + (st n').1) / 2) a
          then ((st n').1, ((st n').2 + (st n').1) / 2)
          else (((st n').2 + (st n').1) / 2, (st n').2) := by simp only [st]
        rw [hife]
        by_cases h : hinf (st n').1 (((st n').2 + (st n').1) / 2) a
        · left; rw [ite_eq_left h]
        · right; rw [ite_eq_right h]; dsimp only; ring_nf
    have hss1 : s (n' + 1) = s n' ∨ s (n' + 1) = (s n' + t n') / 2:= by
        rw [hs1, hs2, hs3]
        rcases hssucc with hl | hr
        · left; linarith
        · right; exact hr
    have hsgs : s n' ≤ s (n' + 1) := by
      rcases hss1 with hl | hr
      · linarith
      · calc s (n' + 1) = (s n' + t n')/2 := by apply hr
          _≥ (s n' + s n')/2 := by linarith[hstineq n']
          _= s n' := by field_simp; ring
    apply hsgs
  have hsmon : seq_mon s := by
    left
    exact hmonsincr
  have hsconv0 : seq_conv s := by apply thm_8_26 s hsmon hsbound
  obtain ⟨L, hL⟩ := hsconv0
  have hsconv : seq_conv_spec s L := by apply hL
  have hma : ∀ n : ℕ, -M ≤ a n ∧ a n ≤ M := by 
    intro n
    exact abs_le.mp (hM n)
  have htconv0 : ∀ ε : ℝ, ε > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |t n - L| < ε := by
    intro ε hε
    have hε2 : ε/2 > 0 := by positivity
    have hN1 : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |s n - L| < ε/2 := by apply hL (ε/2) hε2
    obtain ⟨N1, hN1⟩ := hN1
    have hN2 : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |seq_M n - 0| < ε/2 := by apply hMconv (ε/2) hε2
    obtain ⟨N2, hN2⟩ := hN2
    let N := max N1 N2
    have hcon : ∀ n : ℕ, n ≥ N → |t n - L| < ε := by
      intro n hn
      have hn1 : n ≥ N1 := by omega
      have hn2 : n ≥ N2 := by omega
      have htnM : seq_M n = t n - s n := by 
        calc seq_M n = 2 ^ ((2 - n - 1) : ℤ) * M := by trivial
        _= t n - s n := by rw[hstdiff n]
      calc |t n - L| ≤ |t n - s n| + |s n - L| := by apply abs_sub_le
      _= |t n - s n - 0| + |s n - L| := by noncomm_ring
      _= |seq_M n - 0| + |s n - L| := by rw[htnM]
      _< ε/2 + ε/2 := by linarith [hN1 n hn1, hN2 n hn2]
      _= ε := by ring
    exact ⟨N, hcon⟩
  have htconv : seq_conv_spec t L:= by exact htconv0
  have hexbtw : ∀ n : ℕ, ∀ b : ℕ, ∃ b' : ℕ, b' > b ∧ s n ≤ a b' ∧ a b' ≤ t n := by 
    intro n b
    have hgeq : ∀ N : ℕ, ∃ m : ℕ, m ≥ N ∧ (s n ≤ a m ∧ a m ≤ t n) := by
      intro N
      have hs : (st n).1 = s n := by trivial
      have ht : (st n).2 = t n := by trivial
      have h1 : hinf s1 t1 a := by
        intro N
        exact ⟨N, le_refl N, hma N⟩
      have split : ∀ l m u : ℝ, hinf l u a → ¬ hinf l m a → hinf m u a := by
        intro l m u hlu hlm N
        simp only [hinf, not_forall, not_exists, not_and] at hlm
        obtain ⟨N0, hN0⟩ := hlm
        obtain ⟨n, hn, hl, hu⟩ := hlu (max N N0)
        refine ⟨n, le_of_max_le_left hn, ?_, hu⟩
        have := hN0 n (le_of_max_le_right hn) hl
        linarith [not_le.mp this]
      have hinv : ∀ k, hinf (st k).1 (st k).2 a := by
        intro k
        induction k with
        | zero => exact h1
        | succ k ih =>
          show hinf (if hinf (st k).1 (((st k).2 + (st k).1) / 2) a
            then ((st k).1, ((st k).2 + (st k).1) / 2)
            else (((st k).2 + (st k).1) / 2, (st k).2)).1
            (if hinf (st k).1 (((st k).2 + (st k).1) / 2) a
            then ((st k).1, ((st k).2 + (st k).1) / 2)
            else (((st k).2 + (st k).1) / 2, (st k).2)).2 a
          split_ifs with h
          · exact h
          · exact split _ _ _ ih h
      have heinf : hinf (s n) (t n) a := hinv n
      apply heinf
    let b' := b + 1
    have hbb' : b' > b := by omega
    have hgeqb : ∃ m : ℕ, m > b ∧ (s n ≤ a m ∧ a m ≤ t n) := by exact hgeq b'
    exact hgeqb
  choose f hf using hexbtw
  obtain ⟨m, hm0, hmsucc⟩ : ∃ m : ℕ → ℕ, m 0 = f 0 0 ∧ ∀ n, m (n+1) = f (n+1) (m n) :=
  ⟨fun n => Nat.rec (motive := fun _ => ℕ) (f 0 0) (fun k mk => f (k+1) mk) n,
   rfl, fun n => rfl⟩
  have hmmon : ∀ n, m n < m (n+1) := by
    intro n
    rw [hmsucc]
    exact (hf (n+1) (m n)).1
  have hmnatsmon : seq_nat_smon m := by apply hmmon
  have hmbtw0 : ∀ n, s (n+1) ≤ a (m (n+1)) ∧ a (m (n+1)) ≤ t (n+1) := by
    intro n
    rw [hmsucc]
    exact (hf (n+1) (m n)).2
  have hmbtw : ∀ n, s n ≤ a (m n) ∧ a (m n) ≤ t n := by
    intro n
    cases n with
    | zero =>
      rw [hm0]
      have h1 : ∀ n : ℕ, s 0 ≤ a n ∧ a n ≤ t 0 := by
        apply hma
      apply h1
    | succ k => exact hmbtw0 k
  have hmconvspec : seq_conv_spec (s_subseq a m hmmon) L := by
    exact thm_8_38 L s t (s_subseq a m hmmon) hsconv htconv hmbtw
  have hmconv : seq_conv (s_subseq a m hmmon):= by
    exact ⟨L, hmconvspec⟩
  exact ⟨m, hmnatsmon, hmconv⟩

def cont_c (I : Set ℝ) (_hint : interval I) (f : I → ℝ) (c : I) : Prop := ∀ ε : ℝ, ε > 0 → ∃δ : ℝ, δ > 0 ∧ ∀ x : I, |(x : ℝ) - (c : ℝ)| < δ → |f (x : I) - f (c : I)| < ε
def discont_c (I : Set ℝ) (_hint : interval I) (f : I → ℝ) (c : I) : Prop := ¬cont_c I _hint f c

def cont (I : Set ℝ) (_hint : interval I) (f : I → ℝ) : Prop := ∀ c : I , ∀ ε : ℝ, ε > 0 → ∃δ : ℝ, δ > 0 ∧ ∀ x : I, |(x : ℝ) - (c : ℝ)| < δ → |f (x : I) - f (c : I)| < ε
def discont (I : Set ℝ) (_hint : interval I) (f : I → ℝ) : Prop := ¬cont I _hint f

def seq_fun (I : Set ℝ) (_hint : interval I) (a : ℕ → I) (f : I → ℝ) : ℕ → ℝ :=
  (fun n ↦ f (a n))

def seq_iconv (I : Set ℝ) (_hint : interval I) (a : ℕ → I): Prop :=
  ∃ L : I , ∀ ε : ℝ, ε > 0 → ∃ N : ℕ , ∀ n : ℕ, n ≥ N → |(a n : ℝ) - (L : ℝ)| < ε
def seq_iconv_spec (I : Set ℝ) (_hint: interval I) (a : ℕ → I) (L : I): Prop := 
  ∀ ε : ℝ, ε > 0 → ∃ N : ℕ , ∀ n : ℕ, n ≥ N → |(a n : ℝ) - (L : ℝ)| < ε 

theorem thm_9_7 (I : Set ℝ) (hint : interval I) (f : I → ℝ) (c : I) : 
  (cont_c I hint f c) ↔ (∀ a : ℕ → I , seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f) (f c)) := by
  constructor
  · intro hfcont x hxconv ε hε
    have hucont : ∃ δ : ℝ, δ > 0 ∧ ∀ x : I, |(x : ℝ) - (c : ℝ)| < δ → |(f x) - (f c)| < ε := by
      apply hfcont
      apply hε
    obtain ⟨δ, hδp, hδ⟩ := hucont
    have hexistN : ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |(x n : ℝ) - (c : ℝ)| < δ := by exact hxconv δ hδp
    obtain ⟨N1, hN1⟩ := hexistN
    have hxconv : ∀ n : ℕ, n ≥ N1 → |seq_fun I hint x f n - f c| < ε := by
      intro n hn
      have h1 : seq_fun I hint x f n = f (x n) := by trivial
      have h2 : |(x n : ℝ) - (c : ℝ)| < δ := by exact hN1 n hn
      calc |seq_fun I hint x f n - f c| = |f (x n) - f c| := by congr 1
      _< ε := by exact hδ (x n) h2
    exact ⟨N1, hxconv⟩
  · intro a
    by_contra hc
    have hc1 : ¬( ∀ ε : ℝ, ε > 0 → ∃δ : ℝ, δ > 0 ∧ ∀ x : I, |(x : ℝ) - (c : ℝ)| < δ → |f (x : I) - f (c : I)| < ε) := by trivial
    have hcontra : ∃ ε : ℝ, ε > 0 ∧ ∀ δ : ℝ, δ > 0 → ∃ x : I, |(x : ℝ) - (c : ℝ)| < δ ∧ ε ≤ |(f x) - (f c)| := by 
      push Not at hc1
      exact hc1
    obtain ⟨ε, hε, hmain⟩ := hcontra
    have hδxcon : ∀ n : ℕ, 0 < n → ∃ x : I, |(x : ℝ) - (c : ℝ)| < (1/(n : ℝ)) ∧ |(f x) - (f c)| ≥ ε := by 
      intro n hn
      have hdivpos : 1/(n : ℝ) > 0 := by positivity
      exact hmain (1/(n : ℝ)) hdivpos
    choose a ha using hδxcon
    let xseq : ℕ → I := fun
      | 0 => c
      | n + 1 => a (n + 1) (Nat.succ_pos n)
    have hxseq : ∀ n : ℕ, n ≥ 1 → |(xseq n : ℝ) - (c : ℝ)| < (1/(n : ℝ)) ∧ |(f (xseq n)) - (f c)| ≥ ε := by 
      intro n hn
      cases n with
      | zero => omega
      | succ k => exact ha (k + 1) (Nat.succ_pos k)
    have hclaim1 : seq_iconv_spec I hint xseq c := by
      intro ζ hζ
      have hexistN : ∃ N : ℕ, 1 < (N : ℝ) * ζ := by apply thm_7_12 ζ 1 hζ
      obtain ⟨N, hN⟩ := hexistN
      have hNn0 : N ≠ 0 := by
        by_contra
        have h0 : N = 0 := by omega
        have hNζ0 : (N : ℝ) * ζ < 1 := by
          calc (N : ℝ) * ζ = 0 * ζ := by simp[h0]
          _= 0 := by linarith
          _< 1 := by linarith
        have hNc : (N : ℝ) * ζ > 1 := by apply hN
        linarith
      have hN0 : 0 < N:= by omega
      have hN0R : 0 < (N : ℝ) := by nlinarith
      have hN1 : 1 ≤ N := by omega
      have haspζ : (1/(N : ℝ)) < ζ := by
        rw[div_lt_iff₀ hN0R]
        linarith
      have hcon1 : ∀ n : ℕ, N ≤ n → |(xseq n : ℝ) - (c : ℝ)| < ζ := by 
        intro n hn
        have hng0 : n ≥ 1 := by
          calc n ≥ N := by apply hn
          _≥ 1 := by apply hN1
        calc |(xseq n : ℝ) - (c : ℝ)| < (1 / (n : ℝ)) := by apply (hxseq n hng0).1
        _≤ (1 / (N : ℝ)) := by exact one_div_le_one_div_of_le hN0R (by exact_mod_cast hn)
        _< ζ := by apply haspζ
      exact ⟨N, hcon1⟩
    have hclaim2 : ¬(seq_conv_spec (seq_fun I hint xseq f) (f c)) := by
      by_contra 
      have hc0 : ∀ ζ : ℝ, ζ > 0 → ∃ N : ℕ, ∀ n : ℕ, n ≥ N → |(seq_fun I hint xseq f) n - (f c)| < ζ := by trivial
      let ζ := ε/2
      have hζp : ζ > 0 := by positivity
      have hζε : ε ≥ ζ := by 
        calc ζ = ε / 2 := by trivial
        _≤ ε := by nlinarith
      have hc1 : ∀ N : ℕ, ∃ n : ℕ, n ≥ N ∧ |(seq_fun I hint xseq f) n - (f c)| ≥ ζ := by
        intro N'
        let n' := N' + 1
        have hnN' : n' ≥ N' := by omega
        have hng0 : n' ≥ 1 := by omega
        have hseqn' : |(seq_fun I hint xseq f) n' - (f c)| ≥ ζ := by
          calc |(seq_fun I hint xseq f) n' - (f c)| ≥ ε := by apply (hxseq n' hng0).2
          _ ≥ ζ := hζε
        exact ⟨n', hnN', hseqn'⟩
      obtain ⟨N1, hN1⟩ := hc0 ζ hζp
      obtain ⟨n', hn'ge, hn'⟩ := hc1 N1
      have := hN1 n' hn'ge
      linarith
    have hcand : seq_iconv_spec I hint xseq c ∧ ¬(seq_conv_spec (seq_fun I hint xseq f) (f c)) := ⟨hclaim1, hclaim2⟩
    have hconfin : ∃ (a : ℕ → I), seq_iconv_spec I hint a c ∧ ¬(seq_conv_spec (seq_fun I hint a f) (f c)) := by
      exact ⟨xseq, hcand⟩
    obtain ⟨s, hs1, hs2⟩ := hconfin
    rename_i hseq
    exact hs2 (hseq s hs1)

def smulF (I : Set ℝ) (_hint : interval I) (f : I → ℝ) (α : ℝ): I → ℝ := (fun x ↦ α * (f x))
def absF (I : Set ℝ) (_hint : interval I) (f : I → ℝ) : I → ℝ := (fun x ↦ |f x|)
def sumF (I : Set ℝ) (_hint : interval I) (f : I → ℝ) (g : I → ℝ): I → ℝ := (fun x ↦ f x + g x)
def mulF (I : Set ℝ) (_hint : interval I) (f : I → ℝ) (g : I → ℝ): I → ℝ := (fun x ↦ f x * g x)
def spowF (I : Set ℝ) (_hint : interval I) (f : I → ℝ) (k : ℕ): I → ℝ := (fun x ↦ (f x)^k)
noncomputable def recF (I : Set ℝ) (_hint : interval I) (f : I → ℝ) (_hn0 : ∀ x : I, f x ≠ 0) : 
I → ℝ := (fun x ↦ 1/(f x))

theorem thm_9_9a (I : Set ℝ) (hint : interval I) (α : ℝ) (c : I) (f : I → ℝ) (hfcontc : cont_c I hint f c) : cont_c I hint (smulF I hint f α) c := by
  let f' := smulF I hint f α
  have hseq : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f) (f c):= by exact (thm_9_7 I hint f c).1 hfcontc
  have hseqα : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f') (f' c):= by
    intro a ha
    let b := seq_fun I hint a f
    have h1 : seq_conv_spec b (f c) := by apply hseq a ha
    let b' := (s_scl_mul α b)
    have h2 : seq_conv_spec b' (f' c) := by apply thm_8_31a b α (f c) h1
    exact h2
  exact (thm_9_7 I hint f' c).2 hseqα

theorem thm_9_9b (I : Set ℝ) (hint : interval I) (c : I) (f : I → ℝ) (hfcontc : cont_c I hint f c) : cont_c I hint (absF I hint f) c := by
  let f' := absF I hint f
  have hseq : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f) (f c):= by exact (thm_9_7 I hint f c).1 hfcontc
  have hseqa : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f') (f' c):= by
    intro a ha
    let b := seq_fun I hint a f
    have h1 : seq_conv_spec b (f c) := by apply hseq a ha
    let b' := (s_abs b)
    have h2 : seq_conv_spec b' (f' c) := by apply thm_8_31b (f c) b h1
    exact h2
  exact (thm_9_7 I hint f' c).2 hseqa

theorem thm_9_9c (I : Set ℝ) (hint : interval I) (c : I) (f : I → ℝ) (hfcontc : cont_c I hint f c) (g : I → ℝ) (hgcontc : cont_c I hint g c) : cont_c I hint (sumF I hint f g) c := by
  let f' := sumF I hint f g
  have hseqf : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f) (f c):= by exact (thm_9_7 I hint f c).1 hfcontc
  have hseqg : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a g) (g c):= by exact (thm_9_7 I hint g c).1 hgcontc
  have hseqs : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f') (f' c):= by
    intro a ha
    let bf := seq_fun I hint a f
    let bg := seq_fun I hint a g
    have h1f : seq_conv_spec bf (f c) := by apply hseqf a ha
    have h1g : seq_conv_spec bg (g c) := by apply hseqg a ha
    let b' := (ss_add bf bg)
    have hL : f' c = (f c) + (g c) := by trivial
    have h2 : seq_conv_spec b' (f' c) := by apply thm_8_31c (f c) (g c) bf h1f bg h1g
    exact h2
  exact (thm_9_7 I hint f' c).2 hseqs

theorem thm_9_9d (I : Set ℝ) (hint : interval I) (c : I) (f : I → ℝ) (hfcontc : cont_c I hint f c) (g : I → ℝ) (hgcontc : cont_c I hint g c) : cont_c I hint (mulF I hint f g) c := by
  let f' := mulF I hint f g
  have hseqf : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f) (f c):= by exact (thm_9_7 I hint f c).1 hfcontc
  have hseqg : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a g) (g c):= by exact (thm_9_7 I hint g c).1 hgcontc
  have hseqm : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f') (f' c):= by
    intro a ha
    let bf := seq_fun I hint a f
    let bg := seq_fun I hint a g
    have h1f : seq_conv_spec bf (f c) := by apply hseqf a ha
    have h1g : seq_conv_spec bg (g c) := by apply hseqg a ha
    let b' := (ss_mul bf bg)
    have hL : f' c = (f c) * (g c) := by trivial
    have h2 : seq_conv_spec b' (f' c) := by apply thm_8_31d (f c) (g c) bf h1f bg h1g
    exact h2
  exact (thm_9_7 I hint f' c).2 hseqm

theorem thm_9_9e (I : Set ℝ) (hint : interval I) (k : ℕ) (c : I) (f : I → ℝ) (hfcontc : cont_c I hint f c) : cont_c I hint (spowF I hint f k) c := by
  let f' := spowF I hint f k
  have hseq : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f) (f c):= by exact (thm_9_7 I hint f c).1 hfcontc
  have hseqk : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f') (f' c):= by
    intro a ha
    let b := seq_fun I hint a f
    have h1 : seq_conv_spec b (f c) := by apply hseq a ha
    let b' := (s_scl_pow k b)
    have h2 : seq_conv_spec b' (f' c) := by apply thm_8_31e b (f c) k h1
    exact h2
  exact (thm_9_7 I hint f' c).2 hseqk

theorem thm_9_9f (I : Set ℝ) (hint : interval I) (c : I) (f : I → ℝ) (hfcontc : cont_c I hint f c) (hn0 : ∀ x : I, f x ≠ 0) : cont_c I hint (recF I hint f hn0) c := by
  let f' := recF I hint f hn0
  have hseq : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f) (f c):= by exact (thm_9_7 I hint f c).1 hfcontc
  have hseqk : ∀ a : ℕ → I, seq_iconv_spec I hint a c → seq_conv_spec (seq_fun I hint a f') (f' c):= by
    intro a ha
    let b := seq_fun I hint a f
    have hbn0 : ∀ n : ℕ, b n ≠ 0 := by 
      intro n
      apply hn0
    have hcn0 : f c ≠ 0 := by apply hn0
    have h1 : seq_conv_spec b (f c) := by apply hseq a ha
    let b' := (s_rec b)
    have h2 : seq_conv_spec b' (f' c) := by apply thm_8_31f b (f c) h1 hbn0 hcn0
    exact h2
  exact (thm_9_7 I hint f' c).2 hseqk

theorem _at_cont_to_contc (I : Set ℝ) (hint : interval I) (f : I → ℝ) (c : I) (hcont : cont I hint f) : cont_c I hint f c := by apply hcont c

def subset (I J : Set ℝ) : Prop := ∀ x : ℝ, x ∈ J → x ∈ I

def resF (I J: Set ℝ) (_hint : interval I) (_hjnt : interval J) (hsub : subset I J) (f : I → ℝ) : J → ℝ := fun x ↦ f ⟨x.1, hsub x.1 x.2⟩

theorem thm_9_12 (I J: Set ℝ) (hint : interval I) (hjnt : interval J) (hsub : subset I J) (f : I → ℝ) (c : J) (hcont : cont_c I hint f ⟨c.1, hsub c.1 c.2⟩) : cont_c J hjnt (resF I J hint hjnt hsub f) c := by
  rw[cont_c]
  intro ε hε 
  have hcontI : ∃ δ : ℝ, δ > 0 ∧ ∀ x : I, |(x : ℝ) - (c : ℝ)| < δ → |f x - f ⟨c.1, hsub c.1 c.2⟩| < ε := by
    apply hcont ε hε
  obtain ⟨δ, hδ, hxI⟩ := hcontI
  have hcontJ : ∀ (x : J), |(x : ℝ) - (c : ℝ)| < δ → |f ⟨x.1, hsub x.1 x.2⟩ - f ⟨c.1, hsub c.1 c.2⟩| < ε := by
    intro x hx
    have hxinI : (x : ℝ) ∈ I := by apply hsub x x.2
    apply hxI ⟨x, hxinI⟩ hx
  exact ⟨δ, hδ, hcontJ⟩
  
theorem thm_9_15 (I : Set ℝ) (a b : I) (hab : a ≤ b) (hint : ccinterval_ab I a b) (f : I → ℝ) (hcont : cont I (_at_intab_to_int I a b hint) f) (y : ℝ) (hy: (f a ≤ y ∧ y ≤ f b) ∨ (f a ≥ y ∧ y ≥ f b)) : ∃ c : I, (a ≤ c ∧ c ≤ b) → (f c = y) := by
  if y = f a then
    have ha : a ≤ a ∧ a ≤ b := by
      have haa : a ≤ a := by rfl
      exact ⟨haa, hab⟩
    have hfa0 : y = f a := by omega
    have hfa : f a = y := by linarith
    have hfina : a ≤ a ∧ a ≤ b → f a = y := by
      intro _
      exact hfa
    exact ⟨a, hfina⟩
  else if y = f b then
    have ha : a ≤ b ∧ b ≤ b := by
      have hbb : b ≤ b := by rfl
      exact ⟨hab, hbb⟩
    have hfa0 : y = f b := by omega
    have hfa : f b = y := by linarith
    have hfina : a ≤ b ∧ b ≤ b → f b = y := by
      intro _
      exact hfa
    exact ⟨b, hfina⟩
  else
    have hfayb : (f a < y ∧ y < f b) ∨ (f b < y ∧ y < f a) := by
      have ha : y ≠ f a := by omega
      have hb : y ≠ f b := by omega
      rcases hy with ⟨hl, hr⟩|⟨hl, hr⟩
      · have h1 : f a < y := by order
        have h2 : y < f b := by order
        exact Or.inl ⟨h1, h2⟩
      · have h1 : f a > y := by order
        have h2 : y > f b := by order
        exact Or.inr ⟨h2, h1⟩
    have hgengrt : ∀ g : I → ℝ, ∀ y : ℝ, (cont I (_at_intab_to_int I a b hint) g ∧ g a < y ∧ y < g b) → (∃ c : I, (a ≤ c ∧ c ≤ b) → g c = y) := by 
      intro g y ⟨hcontg, hl, hr⟩
      let S : Set I := {x : I| g x ≤ y}
      have hainS : a ∈ S := by simp[S]; linarith [hl]
      have hbound1 : ∀ x : S, (x : ℝ) ≤ (b : ℝ) := by
        intro x
        have hboth : (a : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ (b : ℝ) := by
          apply ((hint x.1).2)
          apply (x.1).2
        apply hboth.2
      have hbound0 : ∀ x : ↑(Subtype.val '' S), (x : ℝ) ≤ (b : ℝ) := by
        intro x
        rcases x.2 with ⟨w, hwS, hw⟩
        simpa [hw] using hbound1 ⟨w, hwS⟩
      have hbound : set_bound_above S := by
        exact ⟨b, hbound0⟩ 
      have hsup : set_sup S := by apply _at_lub_Sproperty S hbound
      obtain ⟨c, hc⟩ := hsup
      have hc_inab : a ≤ c ∧ c ≤ b := by
        have hac : a ≤ c := by
          exact hc.1 ⟨a.1, Set.mem_image_of_mem Subtype.val hainS⟩
        have hbc : c ≤ b := by 
          have hbounds : set_bound_above_spec S b := by exact hbound0
          exact hc.2 b hbounds
        exact ⟨hac, hbc⟩
      have hcI : c ∈ I := by 
        apply (hint c).1 hc_inab
      have hfcy : g ⟨c, hcI⟩ = y := by
        by_contra hcon
        have hcontr : g ⟨c, hcI⟩ ≠ y := by push Not at hcon; exact hcon
        let ε := |g ⟨c, hcI⟩ - y| / 2
        have hεp : ε > 0 := by positivity
        have hδexist : ∃ δ : ℝ, δ > 0 ∧ ∀ x : I, |(x : ℝ) - c| < δ → |g x - g ⟨c, hcI⟩| < ε := by
          exact hcontg ⟨c, hcI⟩ ε hεp
        obtain ⟨δ, hδp, hδ⟩ := hδexist
        if g ⟨c, hcI⟩ < y then
          have hcb : c < b := by
            have h1 : y < g b := by apply hr
            have h2 : c ≤ b := by apply hc_inab.2
            by_contra hcb_cont
            have hcb_cont : c ≥ b := by push Not at hcb_cont; apply hcb_cont
            have hceqb : c = b := by linarith
            have hfceqfb : g ⟨c, hcI⟩ = g b := by simp[hceqb]
            have hfcneqfb : g ⟨c, hcI⟩ < g b := by
              calc g ⟨c, hcI⟩ < y := by trivial
              _< g b := by apply h1
            linarith
          have hxexist : ∃ x : I, x > c ∧ |(x : ℝ) - c| < δ := by
            let x := min (b : ℝ) (c + δ/2)
            have hxgrtc : x > c := by 
              have hxdiffc1 : b > c := by linarith
              have hxdiffc2 : (c + δ/2) > c := by linarith
              dsimp [x]
              exact lt_min (by apply hxdiffc1) (by apply hxdiffc2)
            have hxdiffc : x - c > 0 := by linarith
            have hxleqδ2 : x ≤ (c + δ/2) := by apply min_le_right
            have hxdiffδ : |x - c| < δ := by 
              calc |x - c| = x - c := by apply abs_of_pos hxdiffc
              _≤ c + δ/2 - c := by linarith
              _= δ/2 := by linarith
              _< δ := by linarith
            have hxgrtc : x > c := by linarith
            have hxI : x ∈ I := by
              have haleqx : a ≤ x := by
                calc a ≤ c := by apply hc_inab.1
                _≤ x := by linarith
              have hxleqb : x ≤ b := by apply min_le_left
              apply (hint x).1 ⟨haleqx, hxleqb⟩
            exact ⟨⟨x, hxI⟩, hxgrtc, hxdiffδ⟩
          obtain ⟨x, hxc, hx⟩ := hxexist
          have hεdiffneg : g ⟨c, hcI⟩ - y < 0 := by linarith
          have hfdiffpos : g x - g ⟨c, hcI⟩ > 0 := by 
            by_contra hfdiffpos_cont
            have hfdiffpos_cont : g x ≤ g ⟨c, hcI⟩ := by push Not at hfdiffpos_cont; linarith
            have hxinSc : x ∈ S := by 
              have hfxleqy : g x ≤ y := by
                calc g x ≤ g ⟨c, hcI⟩ := by trivial
                _≤ y := by linarith
              simp[S]
              apply hfxleqy
            have hxleqc : x ≤ c := by apply hc.1 ⟨x, Set.mem_image_of_mem Subtype.val hxinSc⟩
            linarith
          have habs : |g x - g ⟨c, hcI⟩| < |g ⟨c, hcI⟩ - y| / 2 := by 
            apply hδ x hx
          have habs2 : |g x - g ⟨c, hcI⟩| < (y - g ⟨c, hcI⟩) / 2 := by 
            calc (y - g ⟨c, hcI⟩) / 2 = |g ⟨c, hcI⟩ - y| / 2 := by rw[abs_of_neg]; ring_nf; apply hεdiffneg
            _> |g x - g ⟨c, hcI⟩| := by apply habs
          have habs3 : g x - g ⟨c, hcI⟩ < (y - g ⟨c, hcI⟩) / 2 := by 
            calc g x - g ⟨c, hcI⟩ = |g x - g ⟨c, hcI⟩| := by rw[abs_of_pos]; apply hfdiffpos
            _< (y - g ⟨c, hcI⟩) / 2 := by apply habs2
          have hfxy : g x ≤ y := by linarith
          have hxS : x ∈ S := by simp[S]; apply hfxy
          have hsupc : ∀ e : S, (e : ℝ) ≤ (c : ℝ) := by 
            intro e
            apply hc.1 ⟨e.1, ⟨e.1, e.2, rfl⟩⟩
          have hsupn : ∃ e : S, (e : ℝ) > (c : ℝ) := by
            exact ⟨⟨x, hxS⟩, hxc⟩ 
          have := hsupc ⟨x, hxS⟩
          linarith
        else
          have helse : g ⟨c, hcI⟩ > y := by order
          have hcb : a < c := by
            have h1 : g a < y := by apply hl
            have h2 : a ≤ ⟨c, hcI⟩ := by apply hc_inab.1
            by_contra hcb_cont
            have hcb_cont : a ≥ ⟨c, hcI⟩ := by push Not at hcb_cont; apply hcb_cont
            have haeqc : a = ⟨c, hcI⟩ := by apply le_antisymm h2 hcb_cont
            have hfceqfb : g a = g ⟨c, hcI⟩ := by simp[haeqc]
            have hfcneqfb : g a < g ⟨c, hcI⟩ := by
              calc g a < y := by trivial
              _< g ⟨c, hcI⟩ := by apply helse
            linarith
          have hxexist : ∃ z : I, z < c ∧ |(z : ℝ) - c| < δ := by 
            let z := max (a : ℝ) (c - δ/2)
            have hxgrtc : z < c := by 
              have hzdiffc1 : (a : ℝ) < c := by linarith
              have hzdiffc2 : (c - δ/2) < c := by linarith
              dsimp [z]
              exact max_lt (by apply hzdiffc1) (by apply hzdiffc2)
            have hzdiffc : z - c < 0 := by linarith
            have hzgeqδ2 : z ≥ (c - δ/2) := by apply le_max_right
            have hzdiffδ : |z - c| < δ := by 
              calc |z - c| = - (z - c):= by apply abs_of_neg hzdiffc
              _≤ c - c + δ/2 := by linarith
              _= δ/2 := by linarith
              _< δ := by linarith
            have hzgrtc : z < c := by linarith
            have hzI : z ∈ I := by
              have haleqz : a ≤ z := by apply le_max_left
              have hxleqz : z ≤ b := by
                calc z ≤ c := by linarith
                _≤ b := by linarith
              apply (hint z).1 ⟨haleqz, hxleqz⟩
            exact ⟨⟨z, hzI⟩, hxgrtc, hzdiffδ⟩
          obtain ⟨z, hzc, hz⟩ := hxexist
          have hzx : ∀ x : S, (z : ℝ) ≤ (x : ℝ) ∧ (x : ℝ) ≤ c → g x > y := by
            intro x hx
            have hδdiff : |(x : ℝ) - c| < δ := by 
              have hxdiffcneg : (x : ℝ) - c ≤ 0 := by linarith [hx.2]
              have hzdiffcneg : (z : ℝ) - c < 0 := by linarith [hzc]
              calc |(x : ℝ) - c| = -((x : ℝ) - c) := by apply abs_of_nonpos hxdiffcneg
              _= c - (x : ℝ) := by ring
              _≤ c - (z : ℝ) := by linarith[hx.1]
              _= -((z : ℝ) - c) := by ring
              _= |(z : ℝ) - c| := by rw[←abs_of_neg hzdiffcneg]
              _< δ := by apply hz
            have hεdiffpos : g ⟨c, hcI⟩ - y > 0 := by linarith
            have hfdiffneg : g x - g ⟨c, hcI⟩ < 0 := by 
              have hfdiffpos : g x < g ⟨c, hcI⟩ := by
                calc g x ≤ y := by apply x.2
                _< g ⟨c, hcI⟩ := by trivial
              linarith
            have habs : |g x - g ⟨c, hcI⟩| < |g ⟨c, hcI⟩ - y| / 2 := by 
              apply hδ x hδdiff
            have habs2 : |g x - g ⟨c, hcI⟩| < (g ⟨c, hcI⟩ - y) / 2 := by 
              calc (g ⟨c, hcI⟩ - y) / 2 = |g ⟨c, hcI⟩ - y| / 2 := by rw[abs_of_pos]; ring_nf; apply hεdiffpos
              _> |g x - g ⟨c, hcI⟩| := by apply habs
            have habs3 : - g x + g ⟨c, hcI⟩ < (g ⟨c, hcI⟩ - y) / 2 := by 
              calc - g x + g ⟨c, hcI⟩ = |g x - g ⟨c, hcI⟩| := by rw[abs_of_neg]; ring_nf; apply hfdiffneg
              _< (g ⟨c, hcI⟩ - y) / 2 := by apply habs2
            have hfxy : y < g x := by linarith
            linarith
          have hxS : ∀ x : S, (x : ℝ) < (z : ℝ) := by
            by_contra hxScont
            have hex : ∃ x : S, (x : ℝ) ≥ (z : ℝ) := by push Not at hxScont; exact hxScont
            obtain ⟨x, hx⟩ := hex
            if (x : ℝ) > c then 
              have hxleqc : x ≤ c := by apply hc.1 ⟨x, Set.mem_image_of_mem Subtype.val x.2⟩
              linarith
            else 
              have helse0 : (x : ℝ) ≤ c := by linarith
              have hfx1 : g x > y := by apply hzx x ⟨hx, helse0⟩
              have hxnS : g x ≤ y := by apply x.2
              linarith
          have hxS0 : ∀ x : S, (x : ℝ) ≤ (z : ℝ) := by intro x; linarith [hxS x]
          have hxS1 : ∀ x : Subtype.val '' S, (x : ℝ) ≤ (z : ℝ) := by
            intro x
            rcases x.2 with ⟨w, hwS, hw⟩
            simpa [hw] using hxS0 ⟨w, hwS⟩
          have hzbound : set_bound_above_spec S z := by apply hxS1
          have hzcineq : c ≤ z := by apply hc.2 z hzbound
          linarith
      have hfin : a ≤ c ∧ c ≤ b → g ⟨c, hcI⟩ = y := by
        intro _
        exact hfcy
      exact ⟨⟨c, hcI⟩, hfin⟩
    rcases hfayb with ⟨hl, hr⟩|⟨hl, hr⟩
    · exact hgengrt f y ⟨hcont, hl, hr⟩
    · have hIint : interval I := by apply _at_intab_to_int I a b hint
      let g : I → ℝ := smulF I hIint f (-1)
      have hcontsmulf_c : ∀ c : I, cont_c I hIint (smulF I hIint f (-1)) c := by
        intro c
        apply thm_9_9a I hIint (-1) c f (_at_cont_to_contc I hIint f c hcont)
      have hcontg_c : ∀ c : I, cont_c I hIint g c := by 
        intro c
        dsimp only [g]
        exact hcontsmulf_c c
      have hcontg : cont I hIint g := by apply hcontg_c
      have hga : g a = - f a := by 
        calc g a = (-1) * f a := by trivial
        _= -f a := by linarith
      have hgai : g a < -y := by linarith
      have hgb : g b = - f b := by 
        calc g b = (-1) * f b := by trivial
        _= -f b := by linarith
      have hgbi : -y < g b := by linarith
      have hfing : ∃ c : I, a ≤ c ∧ c ≤ b → g c = -y := by 
        exact hgengrt g (-y) ⟨hcontg, hgai, hgbi⟩
      obtain ⟨c, hc⟩ := hfing
      have hfin : ∃ c : I, a ≤ c ∧ c ≤ b → f c = y := by 
        use c
        have hfgrel : (g c = - y) → (f c = y) := by  
          intro h1
          have h2 : f c = (-1) * g c := by
            have h2i : g c = (-1) * f c := by trivial
            linarith
          calc f c = (-1) * g c := by apply h2
          _= (-1) * (-y) := by linarith
          _= y := by ring
        intro hc'
        apply hfgrel (hc hc')
      exact hfin

theorem thm_9_20 (I : Set ℝ) (a b : I) (hab : a ≤ b) (hint : ccinterval_ab I a b) (f : I → ℝ) (hcont : cont I (_at_intab_to_int I a b hint) f) : (∃ c : I, set_sup_spec ({f x | x : I}) (f c)) ∧ (∃ d : I, set_inf_spec ({f x | x : I}) (f d)):= by
  have hIint : interval I := by apply _at_intab_to_int I a b hint
  have hgeneralsup : ∀ (f : I → ℝ), (cont I hIint f) → ∃ c : I, set_sup_spec ({f x | x : I}) (f c) := by
    intro f hcont
    let S := {f x | x : I}
    have hbounda : set_bound_above S := by
      by_contra hcont0
      have hcontra : ∀ b : ℝ, ∃ x : S, (x : ℝ) > b := by rw[set_bound_above] at hcont0; push Not at hcont0; apply hcont0
      have hpstep : ∀ n : ℕ, ∃ x : I, (f x) > n := by 
        intro n
        obtain ⟨x', hx'⟩ := hcontra (n : ℝ)
        have hxfxS : ∃ x : I, f x = x' := by apply x'.2
        obtain ⟨x, hx⟩ := hxfxS
        have hfin0 : f x > n := by 
          calc f x = x' := by apply hx
          _> n := by apply hx'
        exact ⟨x, hfin0⟩ 
      choose x n using hpstep
      let b' := max |(a : ℝ)| |(b : ℝ)|
      have hb' : -b' ≤ (a : ℝ) ∧ (b : ℝ) ≤ b' := by
        constructor
        · exact neg_le_of_abs_le (le_max_left _ _)
        · exact le_of_abs_le (le_max_right _ _)
      have h1 :∀ n : ℕ, a ≤ (x n : ℝ) ∧ (x n : ℝ) ≤ (b : ℝ) := by
        intro n
        apply ((hint (x n)).2)
        apply (x n).2
      have hseqbound0 : ∀ n : ℕ, |(x n : ℝ)| ≤ b' := by
        intro n
        have h2 : -b' ≤ (x n : ℝ) ∧ (x n : ℝ) ≤ b' := by
          constructor
          · calc -b' ≤ (a : ℝ) := by apply hb'.1
            _≤ (x n : ℝ) := by apply (h1 n).1
          · calc (x n : ℝ) ≤ (b : ℝ) := by apply (h1 n).2
            _≤ b' := by apply hb'.2
        have h3 : |(x n : ℝ)| ≤ b' := by apply abs_le.2 h2
        exact h3
      let xₙ := (fun n ↦ (x n : ℝ))
      have hseqbound : seq_bound xₙ := by
        rw[seq_bound]
        use b'
      have hconsubs : ∃ (b : ℕ → ℕ) (hb : seq_nat_smon b) , seq_conv (s_subseq xₙ b hb) := by
        apply thm_8_47 xₙ hseqbound
      obtain ⟨bₙ, hbₙ, hbconv⟩ := hconsubs
      let xb := s_subseq xₙ bₙ hbₙ
      obtain ⟨L, hL⟩ := hbconv
      have hinint : ∀ n : ℕ, a ≤ xb n ∧ xb n ≤ b := by 
        intro n
        constructor
        · calc a ≤ (x (bₙ n) : ℝ) := by apply (h1 (bₙ n)).1
          _= xₙ (bₙ n) := by trivial
          _= xb n := by trivial
        · calc b ≥ (x (bₙ n) : ℝ) := by apply (h1 (bₙ n)).2
          _= xₙ (bₙ n) := by trivial
          _= xb n := by trivial
      have hseqconvspec : seq_conv_spec xb L := by apply hL
      have hLinab : a ≤ L ∧ L ≤ b := by apply thm_8_13 a b L hab xb hseqconvspec hinint
      have hLinI : L ∈ I := by apply (hint L).1 hLinab
      have hbₙnrel : ∀ n : ℕ, bₙ n ≥ n := by 
        intro n
        induction n with
        |zero => simp
        |succ n' ih =>
          have ih0 : bₙ n' ≥ n' := by apply ih
          have hbb1ineq0 : bₙ (n' + 1) > bₙ n' := by apply hbₙ
          have hbb1ineq : bₙ (n' + 1) ≥ bₙ n'  +1 := by omega 
          calc bₙ (n' + 1) ≥ bₙ n' + 1 := by apply hbb1ineq
          _≥ n' + 1 := by linarith[ih0]
      have hxₙinI : ∀ n : ℕ, xb n ∈ I := by
        intro n
        apply (hint (xb n)).1 (hinint n)
      let xbI : ℕ → I:= (fun n ↦ ⟨xb n, hxₙinI n⟩)
      let fxbI : ℕ → ℝ := (seq_fun I hIint xbI f)
      have hnoncon : ¬(seq_conv fxbI) := by
        have hnonbound : ¬(seq_bound fxbI) := by
          have hnonbounda : ¬(seq_bound_above fxbI) := by 
            rw[seq_bound_above]
            push Not
            intro bound
            let bceil := (Nat.ceil bound + 1 : ℕ)
            have hbc : bound < bceil := by
              calc bound ≤ Nat.ceil bound := by apply Nat.le_ceil bound
              _< Nat.ceil bound + 1 := by simp
              _= bceil := by simp[bceil]
            have hfbceil : fxbI bceil > bceil := by
              calc fxbI bceil = f (xbI bceil) := by trivial
              _= f ⟨(xb bceil), hxₙinI bceil⟩ := by trivial
              _= f ⟨(xₙ (bₙ bceil)), hxₙinI bceil⟩ := by trivial
              _= f (x (bₙ bceil)) := by trivial
              _> (bₙ bceil : ℕ) := by apply n (bₙ bceil)
              _≥ (bceil : ℕ) := by simp[hbₙnrel bceil]
            have hfbceil0 : bound < fxbI bceil := by 
              calc bound < bceil := by apply hbc
              _< fxbI bceil := by omega
            exact ⟨bceil, hfbceil0⟩
          by_contra hcont
          have hbounda : seq_bound_above fxbI := by apply (_at_bound_to_both fxbI hcont).1
          absurd hnonbounda hbounda
          trivial
        by_contra hcont
        have hbound : seq_bound fxbI := by apply thm_8_22 fxbI hcont
        absurd hnonbound hbound
        trivial
      have hconncont : seq_conv_spec (seq_fun I hIint xbI f) (f ⟨L, hLinI⟩):= by
        have hfonL : cont_c I hIint f ⟨L, hLinI⟩ := by exact hcont ⟨L, hLinI⟩
        have hconvI : seq_iconv_spec I hIint xbI ⟨L, hLinI⟩ := by
          rw[seq_iconv_spec]
          apply hseqconvspec
        apply ((thm_9_7 I hIint f ⟨L, hLinI⟩).1 hfonL) xbI hconvI
      have hconncont : seq_conv_spec fxbI (f ⟨L, hLinI⟩):= by trivial
      have honvcont : seq_conv fxbI := by exact ⟨f ⟨L, hLinI⟩, hconncont⟩
      absurd hnoncon honvcont
      trivial
    have hsupS : set_sup S := by apply _at_lub_Sproperty S hbounda
    obtain ⟨M, hM⟩ := hsupS
    have hexistfxn : ∀ n : ℕ, ∃ x : I, f x > M - (1/(n + 1 : ℝ)) := by 
      intro n
      by_contra hcontra
      have hcontra : ∀ x : I, f x ≤ M - (1/(n + 1 : ℝ)) := by push Not at hcontra; apply hcontra
      have hcontra : ∀ u : S, u ≤ M - (1/(n + 1: ℝ)) := by
        simp[S]
        intro x hx 
        calc f ⟨x, hx⟩ ≤ M - (1/(n + 1: ℝ)) := by apply hcontra
        _= M - ((n + 1: ℝ))⁻¹ := by ring
      have hboundan : set_bound_above_spec S (M - (1/(n + 1: ℝ))) := by apply hcontra
      have hineqless : M - 1 / (n + 1: ℝ) < M := by
        have hpos : 0 < 1 / (n +1 : ℝ) := by positivity
        linarith
      have hineqgeq : (M - (1/(n + 1: ℝ))) ≥ M := by apply hM.2 (M - (1/(n + 1: ℝ))) hboundan
      have habsurd : ¬ (M - (1/(n + 1: ℝ))) < M := by linarith
      absurd habsurd hineqless
      trivial
    choose xn hxn using hexistfxn
    let mn1seq : ℕ → ℝ := (fun n ↦ M - (1 / (n + 1: ℝ)))
    let s1 : ℕ → ℝ := (fun n ↦ M)
    have hs1conv : seq_conv_spec s1 M := by
      have hs1 : ∀ n : ℕ, s1 n = M := by intro n; trivial
      apply _at_const_seq_lim s1 M hs1
    have hmn1conv : seq_conv_spec mn1seq M := by
      let s2 : ℕ → ℝ := (fun n ↦ - (1 / (n + 1: ℝ)))
      have hs2conv : seq_conv_spec s2 0 := by
        intro ε hε 
        let N := (Nat.ceil (1 / ε)) + 1
        use N
        intro n hn
        have h1npos : (1 / (n + 1: ℝ)) ≥ 0 := by positivity
        have h1nneg : - (1 / (n + 1: ℝ)) ≤ 0 := by linarith
        calc |(fun n ↦ -(1 / (n + 1: ℝ))) n - 0| = |-(1 / (n + 1: ℝ)) - 0| := by gcongr 1
        _= |- (1 / (n + 1: ℝ))| := by simp
        _= - ( - (1 / (n + 1: ℝ))) := by apply abs_of_nonpos h1nneg
        _= (1 / (n + 1: ℝ)) := by ring
        _≤ (1 / (N + 1: ℝ)) := by gcongr
        _= (1 / (((Nat.ceil (1 / ε)) + 1) + 1 : ℝ)) := by congr; simp[N]
        _< (1 / ((Nat.ceil (1 / ε)) + 1: ℝ)) := by gcongr; linarith
        _≤ (1 / (1 / ε + 1)) := by gcongr; apply Nat.le_ceil (1/ε)
        _< (1 / (1 / ε)) := by gcongr; linarith
        _= ε := by simp
      have hsumconv : seq_conv_spec (ss_add s1 s2) (M) := by
        have hM0 : M = M + 0 := by linarith
        rw[hM0]
        apply thm_8_31c M 0 s1 hs1conv s2 hs2conv
      have hsumrw : ss_add s1 s2 = mn1seq := by trivial
      rw[hsumrw] at hsumconv
      apply hsumconv
    have hbetween : ∀ n : ℕ, mn1seq n ≤ f (xn n) ∧ f (xn n) ≤ s1 n := by
      intro n
      constructor
      · linarith[hxn n]
      · have hfxn : f (xn n) ∈ S := by dsimp[S]; use (xn n)
        apply hM.1 ⟨f (xn n), hfxn⟩
    let fxn : ℕ → ℝ := (fun n ↦ f (xn n))
    have hxnconvM : seq_conv_spec fxn M := by apply thm_8_38 M mn1seq s1 fxn hmn1conv hs1conv hbetween
    let xnR : ℕ → ℝ := (fun n ↦ (xn n : ℝ))
    have hxnRbound : seq_bound xnR := by
      have haxnb : ∀ n : ℕ, (a : ℝ) ≤ xnR n ∧ xnR n ≤ (b : ℝ) := by
        intro n
        constructor
        · calc (a : ℝ) ≤ (xn n : ℝ) := by simp[((hint (xn n)).2)]
          _= xnR n := by trivial
        · calc xnR n = (xn n : ℝ) := by trivial
          _≤ b := by simp[((hint (xn n)).2)]
      rw[seq_bound]
      apply _at_both_to_bound_ineq xnR a b haxnb
    have hexistsconvsubs : ∃ (b : ℕ → ℕ) (hb : seq_nat_smon b) , seq_conv (s_subseq xnR b hb) := by
      apply thm_8_47 xnR hxnRbound
    obtain ⟨bseq, hbseq, hsub⟩ := hexistsconvsubs
    let xnRb : ℕ → ℝ := s_subseq xnR bseq hbseq
    have hxnRbconv : seq_conv xnRb := by apply hsub
    obtain ⟨c, hc⟩ := hxnRbconv
    have hfxnkconvc : seq_conv_spec xnRb c := by exact hc
    have hxnRbinab : ∀ n : ℕ, a ≤ xnRb n ∧ xnRb n ≤ b := by
      intro n
      constructor
      · calc (a : ℝ) ≤ (xn (bseq n) : ℝ) := by simp[(hint (xn (bseq n) : ℝ)).2]
        _= xnR (bseq n) := by trivial
        _= xnRb n := by trivial
      · calc xnRb n = xnR (bseq n) := by trivial
        _= (xn (bseq n) : ℝ) := by trivial
        _≤ (b : ℝ) := by simp[(hint (xn (bseq n) : ℝ)).2]
    have hacb : a ≤ c ∧ c ≤ b := by apply thm_8_13 a b c hab xnRb; apply hfxnkconvc; apply hxnRbinab
    have hcinI : c ∈ I := by apply (hint c).1 hacb
    have hxnRbinI : ∀ n : ℕ, xnRb n ∈ I := by 
      intro n
      apply (hint (xnRb n)).1 (hxnRbinab n)
    let fxnRb : ℕ → ℝ := (fun n ↦ f ⟨xnRb n, hxnRbinI n⟩)
    have hfxnRbtofxnrel : ∀ n : ℕ, fxn (bseq n) = fxnRb n := by
      intro n
      have hxnxnR : ∀ n : ℕ, xnR n ∈ I := by intro n; simp[xnR]
      calc fxn (bseq n) = f (xn (bseq n)) := by trivial
      _= f ⟨xnR (bseq n), hxnxnR (bseq n)⟩ := by trivial
      _= f ⟨xnRb n, hxnRbinI n⟩ := by trivial
      _= fxnRb n := by trivial
    let xnRbI : ℕ → I := (fun n ↦ ⟨xnRb n, hxnRbinI n⟩)
    have hxnRbIiconv : seq_iconv_spec I hIint xnRbI ⟨c, hcinI⟩ := by trivial 
    have hfxnRbconvM : seq_conv_spec fxnRb M := by apply thm_8_45 M fxn bseq hbseq hxnconvM
    have hfin : f ⟨c, hcinI⟩ = M := by
      have hfcontc : cont_c I hIint f ⟨c, hcinI⟩ := by apply hcont
      have hseqconv0 : seq_conv_spec fxnRb (f ⟨c, hcinI⟩) := by
        apply (thm_9_7 I hIint f ⟨c, hcinI⟩).1 hfcontc xnRbI hxnRbIiconv 
      apply thm_8_11 fxnRb (f ⟨c, hcinI⟩) M hseqconv0 hfxnRbconvM
    have hMsup : set_sup_spec S M := by apply hM
    have hfcsup : set_sup_spec S (f ⟨c, hcinI⟩) := by rw[hfin]; apply hMsup
    exact ⟨⟨c, hcinI⟩ , hfcsup⟩ 
  constructor
  · apply hgeneralsup f hcont
  · let g : I → ℝ := smulF I hIint f (-1)
    have hgcont : cont I hIint g := by 
      have hfcontc : ∀ c : I, cont_c I hIint f c := by intro c; apply hcont c
      have hgcontc : ∀ c : I, cont_c I hIint g c := by
        intro c
        apply thm_9_9a I hIint (-1) c f (hfcontc c)
      apply hgcontc
    let S := {f x | x : I}
    let S' := {g x | x : I}
    have hgsup : ∃ c : I, set_sup_spec (S') (g c) := by apply hgeneralsup g hgcont
    obtain ⟨d, hd⟩ := hgsup
    have hsupdef : ∀ x : I, g x ≤ g d := by
      intro x
      have h1 : g x ∈ S' := ⟨x, rfl⟩
      have h2 : ∃ s : S', g x = s := ⟨⟨g x, h1⟩, rfl⟩
      obtain ⟨s, hs⟩ := h2
      calc g x = s := by apply hs
      _≤ g d := by apply hd.1
    have hfginv : ∀ x : I, f x = - g x := by 
      intro x
      have h2 : g x = (-1) * f x := by trivial
      linarith 
    have hinfdef : ∀ x : I, f x ≥ f d := by
      intro x
      calc f x = - g x := by apply hfginv x
      _≥ - g d := by linarith [hsupdef x]
      _= f d := by linarith[hfginv d]
    have hboundbel : set_bound_below_spec S (f d) := by 
      rw[set_bound_below_spec]
      intro x
      have h1 : ∃ xI : I, f xI = x := by apply x.2
      obtain ⟨xI, hxI⟩ := h1
      calc x = f xI := by linarith[hxI]
      _≥ f d := by apply hinfdef xI
    have hsecinfcond : ∀ bb : ℝ, set_bound_below_spec S bb → bb ≤ (f d) := by
      have hsecsupcond : ∀ ba : ℝ, set_bound_above_spec S' ba → ba ≥ (g d) := by
        apply hd.2
      intro bb hbb
      have hbbabove : set_bound_above_spec S' (-bb) := by
        rw[set_bound_above_spec]
        intro gx
        have hexistx : ∃ x : I, g x = gx := by apply gx.2
        obtain ⟨x, hx⟩ := hexistx
        have hbbineq : ∀ x : I, f x ≥ bb := by intro x; apply hbb ⟨f x, ⟨x, rfl⟩⟩
        calc gx = g x := by linarith
        _= (-1) * f x := by trivial
        _= - f x := by ring
        _≤ - bb := by linarith [hbbineq x]
      have hbbgdineq : (-bb) ≥ g d := by apply hd.2 (-bb) hbbabove
      have hbbfdineq : bb ≤ f d := by
        calc bb ≤ - g d := by linarith
        _= f d := by linarith[hfginv d]
      exact hbbfdineq
    have hfdinf : set_inf_spec S (f d) := by exact ⟨hboundbel, hsecinfcond⟩
    exact ⟨d, hfdinf⟩


-- chapter 7
#check thm_7_5
#check thm_7_12
#check thm_7_18a
#check thm_7_18b

-- chapter 8
#check thm_8_11 --limit is unique
#check thm_8_12 --sequences equal after nth element have the same limit
#check thm_8_13 --for convergent sequence in closed interval, its limit is in the interval
#check thm_8_15 --bernoulli's inequality
#check thm_8_16 --convergence of geometric series
#check thm_8_22 --convergent sequence is bounded
#check thm_8_26 --monotonic bounded sequence converges

#check thm_8_31a --scalar prod
#check thm_8_31b --abs
#check thm_8_31c --sum
#check thm_8_31d --prod
#check thm_8_31e --power
#check thm_8_31f --rec
#check thm_8_31g --shifted
#check thm_8_31h --root

#check thm_8_38 --Weak Sandwich Theorem
#check thm_8_42 --Strong Sandwich Theorem
#check thm_8_45 --Subsequence converges to the same limit
#check thm_8_47 --Bolzano-Wierstrass

-- chapter 9
#check thm_9_7 --continuous functions preserve convergent sequences

#check thm_9_9a --scalar prod
#check thm_9_9b --abs
#check thm_9_9c --sum
#check thm_9_9d --prod
#check thm_9_9e --power
#check thm_9_9f --rec

#check thm_9_12 --restriction of cont is cont
#check thm_9_15 --intermediate value theorem
#check thm_9_20 --extreme value theorem
