import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.Complex.AbelLimit
import Mathlib.Tactic

/-! # The Maxwell connection coefficient from an exact telescoping Gauss sum
For the ingoing optical Gauss equation C=1+a+b. In precisely this case
the Nth partial sum telescopes to (1+a)_N(1+b)_N/((C)_N N!).
Euler's limit for Gamma then gives the actual boundary source, without
assuming a hypergeometric connection formula or fitting a QNM list. -/
noncomputable section
namespace AdS5CFT4.Gauge.ROptics.Source
open Complex Filter Finset
open scoped Topology BigOperators

def rise (c:ℂ) (n:ℕ):=∏j∈Finset.range n,(c+j)
def clear (c:ℂ):Prop:=∀j:ℕ,c≠-(j:ℂ)
theorem rise_succ (c:ℂ) (j:ℕ):rise c (j+1)=rise c j*(c+j):=Finset.prod_range_succ _ _
theorem rise_first (c:ℂ) (j:ℕ):rise c (j+1)=c*rise (1+c) j:=by
  induction j with
  | zero=>simp [rise]
  | succ j ih=>rw [rise_succ c (j+1),ih,rise_succ];push_cast;ring
theorem rise_one (j:ℕ):rise 1 j=(j.factorial:ℂ):=by
  induction j with
  | zero=>simp [rise]
  | succ j ih=>rw [rise_succ,ih,Nat.factorial_succ];push_cast;ring
theorem rn {c:ℂ} (h:clear c) (n:ℕ):rise c n≠0:=by
  unfold rise;apply Finset.prod_ne_zero_iff.mpr;intro j _
  exact fun z=>h j (eq_neg_of_add_eq_zero_left z)

def term (a b:ℂ) (n:ℕ):=rise a n*rise b n/(rise (1+a+b) n*(n.factorial:ℂ))
def prodRatio (a b:ℂ) (n:ℕ):=rise (1+a) n*rise (1+b) n/(rise (1+a+b) n*rise 1 n)
private theorem fn (n:ℕ):(n.factorial:ℂ)≠0:=Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
theorem finite_sum (a b:ℂ) (h:clear (1+a+b)) (n:ℕ):
    ∑j∈Finset.range (n+1),term a b j=prodRatio a b n:=by
  induction n with
  | zero=>simp [term,prodRatio,rise]
  | succ n ih=>
    rw [Finset.sum_range_succ,ih];unfold term prodRatio
    rw [rise_first a n,rise_first b n,rise_succ (1+a+b) n,rise_succ (1+a) n,rise_succ (1+b) n]
    rw [rise_one,rise_one,Nat.factorial_succ];push_cast
    have c:=rn h n;have d:1+a+b+(n:ℂ)≠0:=fun e=>h n (eq_neg_of_add_eq_zero_left e)
    have k:(n:ℂ)+1≠0:=by exact_mod_cast (Nat.succ_ne_zero n)
    field_simp [c,d,k,fn];ring

private theorem ratio_cancel {p q r s A B C D F:ℂ} (e:p*q=r*s) (nr:r≠0) (ns:s≠0)
    (nA:A≠0) (nB:B≠0) (nC:C≠0) (nD:D≠0) (nF:F≠0):
    (p*F/C)*(q*F/D)/((r*F/A)*(s*F/B))=A*B/(C*D):=by
  field_simp [nr,ns,nA,nB,nC,nD,nF]
  linear_combination e

theorem gamma_ratio {a b:ℂ} (ha:clear (1+a)) (hb:clear (1+b)) (hc:clear (1+a+b)) {n:ℕ} (hn:n≠0):
    GammaSeq (1+a+b) n*GammaSeq 1 n/(GammaSeq (1+a) n*GammaSeq (1+b) n)=prodRatio a b (n+1):=by
  have nz:(n:ℂ)≠0:=Nat.cast_ne_zero.mpr hn
  have c1:clear 1:=by intro j q;have h:=congrArg Complex.re q;simp at h;linarith [Nat.cast_nonneg (α:=ℝ) j]
  change ((n:ℂ)^(1+a+b)*(n.factorial:ℂ)/rise (1+a+b) (n+1))*((n:ℂ)^(1:ℂ)*(n.factorial:ℂ)/rise 1 (n+1))/
    (((n:ℂ)^(1+a)*(n.factorial:ℂ)/rise (1+a) (n+1))*((n:ℂ)^(1+b)*(n.factorial:ℂ)/rise (1+b) (n+1)))=_
  have e:(n:ℂ)^(1+a+b)*(n:ℂ)^(1:ℂ)=(n:ℂ)^(1+a)*(n:ℂ)^(1+b):=by rw [←cpow_add _ _ nz,←cpow_add _ _ nz];congr 1;ring
  exact ratio_cancel e (cpow_ne_zero_iff.mpr (Or.inl nz)) (cpow_ne_zero_iff.mpr (Or.inl nz))
    (rn ha _) (rn hb _) (rn hc _) (rn c1 _) (fn n)

def connection (a b:ℂ):=Gamma (1+a+b)/(Gamma (1+a)*Gamma (1+b))
theorem partial_limit {a b:ℂ} (ha:clear (1+a)) (hb:clear (1+b)) (hc:clear (1+a+b)):
    Tendsto (fun n=>∑j∈Finset.range n,term a b j) atTop (𝓝 (connection a b)):=by
  have L:=((GammaSeq_tendsto_Gamma (1+a+b)).mul (GammaSeq_tendsto_Gamma 1)).div
    ((GammaSeq_tendsto_Gamma (1+a)).mul (GammaSeq_tendsto_Gamma (1+b))) (mul_ne_zero (Gamma_ne_zero ha) (Gamma_ne_zero hb))
  rw [Gamma_one,mul_one] at L
  apply (tendsto_add_atTop_iff_nat 2).mp
  apply L.congr';filter_upwards [eventually_ne_atTop 0] with n hn
  change GammaSeq (1+a+b) n*GammaSeq 1 n/(GammaSeq (1+a) n*GammaSeq (1+b) n)=∑j∈Finset.range (n+2),term a b j
  rw [finite_sum a b hc (n+1),gamma_ratio ha hb hc hn]

theorem actual_source {a b:ℂ} (ha:clear (1+a)) (hb:clear (1+b)) (hc:clear (1+a+b)):
    Tendsto (fun y:ℝ=>∑' j,term a b j*(y:ℂ)^j) (𝓝[<] 1) (𝓝 (connection a b)):=by
  exact (Complex.tendsto_tsum_powerSeries_nhdsWithin_lt (partial_limit ha hb hc)).comp tendsto_map
#print axioms actual_source
end AdS5CFT4.Gauge.ROptics.Source
