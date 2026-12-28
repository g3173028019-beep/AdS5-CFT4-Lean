import AdS4CFT3.HyperbolicCauchy
import AdS4CFT3.SechFourier
import Mathlib
/-! # Physical T[SU(N)] quiver measures and the common 4/3 Cauchy identity
m, x, η are the dimensionless radius-one physical masses, gauge
scalars, FI parameters. A hyper contributes 1/(2 cosh π(x−m));
the gauged U(n) vector contributes ∏_{i<j}(2sinh π(xj−xi))²/n!.
There is no ABJM Chern--Simons weight or Fermi gas in this model. -/
open Real MeasureTheory Matrix Finset
noncomputable section
namespace AdS5CFT4.Localization.WallHyper
open AdS4CFT3.QuantumGas AdS4CFT3.Oscillatory
abbrev E (N:ℕ):=Fin N→ℝ
def q:=2*π
def c (x:ℝ):=boltz (q*x)
def s (x:ℝ):=2*sinh (π*x)
def phase (e x:ℝ):=char e (q*x)
def Δ {n:ℕ}(x:E n):=pairProd fun i j ↦s (x j-x i)
def hypers {n k:ℕ}(x:E n)(m:E k):=∏i,∏j,c (x i-m j)
theorem hyper_positive (x:ℝ):0<c x:=by unfold c boltz;positivity
theorem phase_add (e f x:ℝ):phase (e+f) x=phase e x*phase f x:=by unfold phase char;rw [←Complex.exp_add];congr 1;push_cast;ring
theorem phase_comm (x y:ℝ):phase x y=phase y x:=by unfold phase char;congr 3;ring
theorem phase_zero (x:ℝ):phase 0 x=1:=by simp [phase,char]
theorem hyperbolic {n:ℕ}(x m:E n):
    (Matrix.of (fun i j ↦c (x i-m j))).det=Δ x*Δ m*hypers x m:=by
  have T:=hyperbolic_cauchy (fun i ↦q*x i) (fun j ↦q*m j)
  have D (a b:ℝ):(q*a-q*b)/2=π*(a-b):=by unfold q;ring
  simpa only [hyperMatrix,hyperRatio,Δ,hypers,c,s,D,mul_sub] using T
theorem Δ_cons {n:ℕ}(x:E (n+1)):
    Δ x=(∏i:Fin n,s (x i.succ-x 0))*Δ (fun i:Fin n ↦x i.succ):=by
  unfold Δ pairProd;rw [Fin.prod_univ_succ]
  simp only [Finset.prod_filter,Fin.prod_univ_succ,lt_irrefl,Fin.not_lt_zero,↓reduceIte,Fin.succ_pos,Fin.succ_lt_succ_iff,one_mul]
theorem Δ_nonzero {n:ℕ}{x:E n}(X:Function.Injective x):Δ x≠0:=by
  unfold Δ pairProd;apply Finset.prod_ne_zero_iff.mpr;intro i _
  apply Finset.prod_ne_zero_iff.mpr;intro j J
  have IJ:i<j:=(Finset.mem_filter.mp J).2
  unfold s;apply mul_ne_zero (by norm_num)
  apply mt sinh_eq_zero.mp;exact mul_ne_zero pi_ne_zero (sub_ne_zero.mpr (fun H ↦IJ.ne (X H).symm))
theorem Δ_zero {n:ℕ}{x:E n}(X:¬Function.Injective x):Δ x=0:=by
  contrapose! X
  intro i j E;by_contra H
  have J (i j:Fin n)(IJ:i<j)(EQ:x i=x j):Δ x=0:=by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j,IJ⟩)
    simp [EQ,s]
  rcases lt_or_gt_of_ne H with A|A
  · exact X (J i j A E)
  · exact X (J j i A E.symm)
#print axioms hyperbolic
end AdS5CFT4.Localization.WallHyper
