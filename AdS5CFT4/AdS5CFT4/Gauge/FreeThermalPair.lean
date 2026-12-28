import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic
/-! Free quadratic shear operator: exact opposite-momentum thermal pair
weights. A bosonic pair-creation matrix element carries √(n+1)√(m+1),
the inverse pair annihilation carries √n√m. For two independent thermal
fermionic modes creation is allowed only in the empty pair and
annihilation in the filled pair. Relative sign from a CAR ordering drops
out of squared amplitudes. These are the transition factors of the
original free quadratic operator for a fixed nonzero pair of modes. -/
noncomputable section
namespace AdS5CFT4.Gauge.FreeThermal
open Real Filter
open scoped BigOperators
def bosonCreate (n m:ℕ):ℝ:=Real.sqrt (n+1)*Real.sqrt (m+1)
def bosonDestroy (n m:ℕ):ℝ:=Real.sqrt n*Real.sqrt m
def bosonComm (n m:ℕ):ℝ:=bosonCreate n m^2-bosonDestroy n m^2
theorem boson_comm_exact (n m:ℕ):bosonComm n m=1+n+m:=by
  unfold bosonComm bosonCreate bosonDestroy
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  ring
def probB (z:ℝ) (n:ℕ):ℝ:=(1-z)*z^n
def occB (z:ℝ):ℝ:=z/(1-z)
theorem probB_hasSum {z:ℝ} (p:0<z) (q:z<1):HasSum (probB z) 1:=by
  unfold probB
  convert (hasSum_geometric_of_lt_one p.le q).mul_left (1-z) using 1
  field_simp [ne_of_gt (sub_pos.mpr q)]
theorem probB_moment {z:ℝ} (p:0<z) (q:z<1):HasSum (fun n:ℕ=>probB z n*n) (occB z):=by
  have h:‖z‖<1:=by simpa [Real.norm_eq_abs,abs_of_pos p] using q
  have A:HasSum (fun n:ℕ=>(n:ℝ)*z^n) (z/(1-z)^2):=hasSum_coe_mul_geometric_of_norm_lt_one h
  have B:=A.mul_left (1-z)
  convert B using 1
  · funext n;unfold probB;ring
  · unfold occB;field_simp [ne_of_gt (sub_pos.mpr q)] <;>ring
theorem boson_inner {z:ℝ} (p:0<z) (q:z<1) (n:ℕ):
    (∑'m:ℕ,probB z m*bosonComm n m)=1+n+occB z:=by
  have A:=((probB_hasSum p q).mul_left (1+(n:ℝ))).add (probB_moment p q)
  simp only [mul_one] at A
  have B:HasSum (fun m:ℕ=>probB z m*bosonComm n m) (1+n+occB z):=by
    convert A using 1
    funext m;rw [boson_comm_exact];ring
  exact B.tsum_eq
theorem boson_pair_weight {z:ℝ} (p:0<z) (q:z<1):
    (∑'n:ℕ,probB z n*(∑'m:ℕ,probB z m*bosonComm n m))=1+2*occB z:=by
  simp_rw [boson_inner p q]
  have A:=((probB_hasSum p q).mul_left (1+occB z)).add (probB_moment p q)
  simp only [mul_one] at A
  have B:HasSum (fun n:ℕ=>probB z n*(1+n+occB z)) (1+2*occB z):=by
    convert A using 1
    · funext n;ring
    · ring
  exact B.tsum_eq
def fermionCreate (n m:Fin 2):ℝ:=(1-n.val)*(1-m.val)
def fermionDestroy (n m:Fin 2):ℝ:=n.val*m.val
def fermionComm (n m:Fin 2):ℝ:=fermionCreate n m^2-fermionDestroy n m^2
theorem fermion_comm_exact (n m:Fin 2):fermionComm n m=1-n.val-m.val:=by
  fin_cases n <;>fin_cases m <;>norm_num [fermionComm,fermionCreate,fermionDestroy]
def probF (z:ℝ) (n:Fin 2):ℝ:=z^n.val/(1+z)
def occF (z:ℝ):ℝ:=z/(1+z)
theorem probF_sum {z:ℝ} (p:0<z):∑ n:Fin 2,probF z n=1:=by
  norm_num [Fin.sum_univ_two,probF];field_simp [show 1+z≠0 by positivity]
theorem probF_moment {z:ℝ} (p:0<z):∑ n:Fin 2,probF z n*n.val=occF z:=by
  norm_num [Fin.sum_univ_two,probF,occF]
theorem fermion_pair_weight {z:ℝ} (p:0<z):
    (∑ n:Fin 2,probF z n*(∑ m:Fin 2,probF z m*fermionComm n m))=1-2*occF z:=by
  norm_num [Fin.sum_univ_two,probF,fermionComm,fermionCreate,fermionDestroy,occF]
  field_simp [show 1+z≠0 by positivity] <;>ring
def gibbs (T E:ℝ):ℝ:=Real.exp (-E/T)
theorem gibbs_mem {T E:ℝ} (t:0<T) (e:0<E):0<gibbs T E ∧ gibbs T E<1:=by
  exact ⟨Real.exp_pos _,Real.exp_lt_one_iff.mpr (by rw [neg_div];exact neg_neg_of_pos (div_pos e t))⟩
theorem occB_physical {T E:ℝ} (t:0<T) (e:0<E):
    occB (gibbs T E)=1/(Real.exp (E/T)-1):=by
  have p:0<E/T:=by positivity
  unfold occB gibbs;rw [neg_div,Real.exp_neg]
  field_simp [(Real.exp_pos (E/T)).ne',(sub_pos.mpr (Real.one_lt_exp_iff.mpr p)).ne'] <;>ring
theorem occF_physical {T E:ℝ} (t:0<T) (e:0<E):
    occF (gibbs T E)=1/(Real.exp (E/T)+1):=by
  unfold occF gibbs;rw [neg_div,Real.exp_neg]
  field_simp [(Real.exp_pos (E/T)).ne',show Real.exp (E/T)+1≠0 by positivity] <;>ring
theorem thermal_pair_factors {T Ω:ℝ} (t:0<T) (w:0<Ω):
    let z:=gibbs T (Ω/2)
    (∑'n:ℕ,probB z n*(∑'m:ℕ,probB z m*bosonComm n m))=
      1+2/(Real.exp (Ω/(2*T))-1) ∧
    (∑ n:Fin 2,probF z n*(∑ m:Fin 2,probF z m*fermionComm n m))=
      1-2/(Real.exp (Ω/(2*T))+1):=by
  dsimp only []
  have ht:0<Ω/2:=by positivity
  obtain ⟨p,q⟩:=gibbs_mem t ht
  rw [boson_pair_weight p q,fermion_pair_weight p,occB_physical t ht,occF_physical t ht]
  have E:Ω/2/T=Ω/(2*T):=by ring
  rw [E];constructor <;>ring
#print axioms thermal_pair_factors
end AdS5CFT4.Gauge.FreeThermal

