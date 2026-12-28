import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic
/-! # Actual noncompact j=1/2 harmonic graph on coherent occupation states

Input the normalized scalar derivative occupation two-site one-loop
matrix of hep-th/0409086 Eq.(3.1), coefficient λ/(8π²). Its diagonal
entry H_a+H_b is the sum of outgoing weights: transferring any d≥1
derivatives to the other site has entry −1/d. Each undirected transfer
edge is uniquely labelled (a,b,d) from (a+d,b) to (a,b+d). We evaluate
the positive *actual graph quadratic form*, not a pre-assigned
hyperboloid Hamiltonian. Only the equal-radius coherent texture is used.
-/
noncomputable section
namespace AdS5CFT4.Perturbative.SL2Coherent
open Complex Finset

def amp (t : ℝ) (q : ℂ) (a b : ℕ) : ℂ :=
  (1-(t:ℂ))*(Real.sqrt t:ℂ)^(a+b)*q^b

def edge (t : ℝ) (q : ℂ) (a b d : ℕ) : ℝ :=
  normSq (amp t q (a+d+1) b-amp t q a (b+d+1))/(d+1)

private theorem normSq_pow_calc (q : ℂ) (n : ℕ) : normSq (q^n)=normSq q^n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,normSq_mul,ih,pow_succ]

theorem amp_norm (t : ℝ) (ht : 0≤t) (q : ℂ) (hq : normSq q=1) (a b : ℕ) :
    normSq (amp t q a b)=(1-t)^2*t^(a+b) := by
  unfold amp
  rw [show (1-(t:ℂ))=((1-t:ℝ):ℂ) by push_cast;ring]
  simp only [normSq_mul,normSq_pow_calc,normSq_ofReal,Real.mul_self_sqrt ht,hq,one_pow,mul_one]
  ring

theorem edge_factor (t : ℝ) (ht : 0≤t) (q : ℂ) (hq : normSq q=1) (a b d : ℕ) :
    edge t q a b d=(1-t)^2*t^a*t^b*(t^(d+1)*normSq (1-q^(d+1))/(d+1)) := by
  have E : amp t q (a+d+1) b-amp t q a (b+d+1)=
      (1-(t:ℂ))*(Real.sqrt t:ℂ)^(a+b+d+1)*q^b*(1-q^(d+1)) := by
    unfold amp
    rw [show a+d+1+b=a+b+d+1 by omega,show a+(b+d+1)=a+b+d+1 by omega,
      show b+d+1=b+(d+1) by omega,pow_add q b (d+1)]
    ring
  unfold edge
  rw [E,show (1-(t:ℂ))=((1-t:ℝ):ℂ) by push_cast;ring]
  simp only [normSq_mul,normSq_pow_calc,normSq_ofReal,Real.mul_self_sqrt ht,hq,one_pow,mul_one]
  rw [show a+b+d+1=a+b+(d+1) by omega,pow_add t (a+b) (d+1),pow_add t a b]
  ring

theorem edge_nonneg (t : ℝ) (q : ℂ) (a b d : ℕ) : 0≤edge t q a b d := by
  unfold edge
  exact div_nonneg (normSq_nonneg _) (by positivity)

def sepTerm (t : ℝ) (q : ℂ) (d : ℕ) : ℝ :=
  t^(d+1)*normSq (1-q^(d+1))/(d+1)

theorem sep_nonneg (t : ℝ) (ht : 0≤t) (q : ℂ) (d : ℕ) : 0≤sepTerm t q d := by
  unfold sepTerm
  exact div_nonneg (mul_nonneg (pow_nonneg ht _) (normSq_nonneg _)) (by positivity)

theorem sep_summable (t : ℝ) (ht : 0≤t) (h1 : t<1) (q : ℂ) (hq : normSq q=1) :
    Summable (sepTerm t q) := by
  have hqn : ‖q‖=1 := by rw [Complex.normSq_eq_norm_sq] at hq;nlinarith [norm_nonneg q]
  have S := (summable_geometric_of_lt_one ht h1).mul_left (4*t)
  apply Summable.of_nonneg_of_le (sep_nonneg t ht q) _ S
  intro d
  have A : ‖1-q^(d+1)‖≤2 := by calc
    _ ≤ ‖(1:ℂ)‖+‖q^(d+1)‖ := norm_sub_le _ _
    _ = 2 := by simp [norm_pow,hqn];ring
  have B : normSq (1-q^(d+1))≤4 := by
    rw [normSq_eq_norm_sq]
    nlinarith [norm_nonneg (1-q^(d+1))]
  unfold sepTerm
  have hd : (0:ℝ)<d+1 := by positivity
  rw [div_le_iff₀ hd,pow_succ]
  nlinarith [mul_nonneg (pow_nonneg ht d) ht,mul_nonneg (pow_nonneg ht d) (mul_nonneg (by norm_num:0≤(4:ℝ)) ht),
    mul_le_mul_of_nonneg_left B (mul_nonneg (pow_nonneg ht d) ht)]

def bondForm (t : ℝ) (q : ℂ) : ℝ :=
  ∑' p : ℕ×ℕ×ℕ,edge t q p.1 p.2.1 p.2.2

theorem actual_coherent_form (t : ℝ) (ht : 0≤t) (h1 : t<1) (q : ℂ) (hq : normSq q=1) :
    Summable (fun p : ℕ×ℕ×ℕ=>edge t q p.1 p.2.1 p.2.2) ∧
    bondForm t q=∑' d,sepTerm t q d := by
  have S:=summable_geometric_of_lt_one ht h1
  have T:=sep_summable t ht h1 q hq
  have U := S.mul_of_nonneg T (fun _=>pow_nonneg ht _) (sep_nonneg t ht q)
  have V := S.mul_of_nonneg U (fun _=>pow_nonneg ht _)
    (fun p=>mul_nonneg (pow_nonneg ht _) (sep_nonneg t ht q _))
  have h (p : ℕ×ℕ×ℕ) :
      edge t q p.1 p.2.1 p.2.2=(1-t)^2*(t^p.1*(t^p.2.1*sepTerm t q p.2.2)) := by
    rw [edge_factor t ht q hq,sepTerm]
    ring
  constructor
  · simp_rw [h]
    exact V.mul_left _
  · unfold bondForm
    simp_rw [h]
    rw [tsum_mul_left,←S.tsum_mul_tsum U V,←S.tsum_mul_tsum T U,
      tsum_geometric_of_lt_one ht h1]
    field_simp [show 1-t≠0 by linarith]

theorem actual_pair_norm (t : ℝ) (ht : 0≤t) (h1 : t<1) (q : ℂ) (hq : normSq q=1) :
    Summable (fun p : ℕ×ℕ=>normSq (amp t q p.1 p.2)) ∧
    (∑' p : ℕ×ℕ,normSq (amp t q p.1 p.2))=1 := by
  have S:=summable_geometric_of_lt_one ht h1
  have U:=S.mul_of_nonneg S (fun _=>pow_nonneg ht _) (fun _=>pow_nonneg ht _)
  simp_rw [amp_norm t ht q hq,pow_add]
  constructor
  · simpa [mul_assoc] using U.mul_left ((1-t)^2)
  · rw [tsum_mul_left,←S.tsum_mul_tsum S U,tsum_geometric_of_lt_one ht h1]
    field_simp [show 1-t≠0 by linarith]

#print axioms actual_coherent_form
#print axioms actual_pair_norm
end AdS5CFT4.Perturbative.SL2Coherent
