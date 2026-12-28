import AdS5CFT4.Perturbative.FourCuspTdual
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Real Noether flux of the original imaginary-coordinate scattering saddle

On the oriented boundary of every finite worldsheet rectangle the original
translation current has zero total flux, with no bulk source. Each of its
four individual arc fluxes tends to the actual change in the null momentum
polygon. Multiplication by 1/(2πα') restores physical incoming momenta
(the common Euclidean factor i has been extracted from X=iχ). -/
noncomputable section
namespace AdS5CFT4.Perturbative.FourCusp.Tdual
open Real Penrose Filter Set MeasureTheory
open scoped Interval Topology
set_option linter.unusedSimpArgs false

def fluxU (a b u l h : ℝ) (i : Fin 4) :=∫v in l..h,deriv (fun s=>chi a b s v i) u/z a b u v^2
def fluxV (a b v l h : ℝ) (i : Fin 4) :=∫u in l..h,deriv (fun s=>chi a b u s i) v/z a b u v^2

theorem exact_U {a b : ℝ} (A : 0<a) (B : |b|<1) (u l h : ℝ) (i : Fin 4) :
    fluxU a b u l h i=y a b u h i-y a b u l i :=by
  unfold fluxU
  simp_rw [(fun v=>(original_canonical_flux A B u v i).1),(fun v=>(yv B a u v i).deriv)]
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>yv B a u t i)
  apply Continuous.intervalIntegrable
  apply Continuous.div continuous_const (show Continuous (fun v=>(D b u v)^2) by unfold D;fun_prop)
  intro v;exact pow_ne_zero _ (positive B u v).ne'

theorem exact_V {a b : ℝ} (A : 0<a) (B : |b|<1) (v l h : ℝ) (i : Fin 4) :
    fluxV a b v l h i=y a b l v i-y a b h v i :=by
  unfold fluxV;simp_rw [(fun u=>(original_canonical_flux A B u v i).2),(fun u=>(yu B a u v i).deriv)]
  rw [intervalIntegral.integral_neg]
  have I : (∫u in l..h,a*WU b v i/(D b u v)^2)=y a b h v i-y a b l v i:=by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _=>yu B a t v i)
    apply Continuous.intervalIntegrable
    apply Continuous.div continuous_const (show Continuous (fun u=>(D b u v)^2) by unfold D;fun_prop)
    intro u;exact pow_ne_zero _ (positive B u v).ne'
  rw [I];ring

theorem no_sources {a b : ℝ} (A : 0<a) (B : |b|<1) (u v s t : ℝ) (i : Fin 4) :
    fluxU a b v s t i+fluxV a b t u v i-fluxU a b u s t i-fluxV a b s u v i=0:=by
  simp only [exact_U A B,exact_V A B];ring

theorem tanh_lim : Tendsto tanh atTop (𝓝 1):=by
  have q:=tendsto_exp_neg_atTop_nhds_zero.pow 2
  have H:=((tendsto_const_nhds (x:=(1:ℝ))).sub q).div ((tendsto_const_nhds (x:=(1:ℝ))).add q) (by norm_num)
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,add_zero,div_one] at H
  apply H.congr;intro t
  change (1-exp (-t)^2)/(1+exp (-t)^2)=tanh t
  simp only [tanh_eq_sinh_div_cosh,sinh_eq,cosh_eq,exp_neg];field_simp

theorem signed_tanh {e : ℝ} (E : e=1∨e= -1) (x : ℝ) : tanh (e*x)=e*tanh x:=by rcases E with rfl|rfl <;>simp [tanh_neg]
theorem signed_abs {e : ℝ} (E : e=1∨e= -1) : |e|≤1:=by rcases E with rfl|rfl <;>norm_num
theorem vertex_limit {a b p q : ℝ} (A : 0<a) (B : |b|<1) (P : p=1∨p= -1) (Q : q=1∨q= -1) (i : Fin 4) :
    Tendsto (fun R=>y a b (p*R) (q*R) i) atTop (𝓝 (edgeX a b p q i)) :=by
  have H {e : ℝ} (E : e=1∨e= -1) : Tendsto (fun R=>tanh (e*R)) atTop (𝓝 e):=by
    simpa only [signed_tanh E,mul_one] using tanh_lim.const_mul e
  have U:=H P;have V:=H Q
  have J:=((U.const_mul b).mul V).const_add 1
  have DN:den b p q≠0:=(den_pos B (signed_abs P) (signed_abs Q)).ne'
  have K : Tendsto (fun R=>edgeX a b (tanh (p*R)) (tanh (q*R)) i) atTop (𝓝 (edgeX a b p q i)):=by
    fin_cases i
    · exact (((U.const_mul (a*sqrt (1+b^2))).mul V).div J DN)
    · exact (U.const_mul a).div J DN
    · exact (V.const_mul a).div J DN
    · exact tendsto_const_nhds
  apply K.congr;intro R;exact congrFun (projection A B (p*R) (q*R)).2.symm i

theorem four_momenta {a b : ℝ} (A : 0<a) (B : |b|<1) (i : Fin 4) :
    let p:=edgeX a b 1 1;let q:=edgeX a b (-1) 1;let s:=edgeX a b (-1) (-1);let t:=edgeX a b 1 (-1);
    Tendsto (fun R=>fluxV a b R (-R) R i) atTop (𝓝 (q i-p i)) ∧
    Tendsto (fun R=> -fluxU a b (-R) (-R) R i) atTop (𝓝 (s i-q i)) ∧
    Tendsto (fun R=> -fluxV a b (-R) (-R) R i) atTop (𝓝 (t i-s i)) ∧
    Tendsto (fun R=>fluxU a b R (-R) R i) atTop (𝓝 (p i-t i)):=by
  have K₁:=vertex_limit A B (p:=1) (q:=1) (Or.inl rfl) (Or.inl rfl) i
  have K₂:=vertex_limit A B (p:= -1) (q:=1) (Or.inr rfl) (Or.inl rfl) i
  have K₃:=vertex_limit A B (p:= -1) (q:= -1) (Or.inr rfl) (Or.inr rfl) i
  have K₄:=vertex_limit A B (p:=1) (q:= -1) (Or.inl rfl) (Or.inr rfl) i
  simp only [one_mul,neg_one_mul] at K₁ K₂ K₃ K₄
  dsimp only;simp only [exact_U A B,exact_V A B,neg_sub]
  exact ⟨K₂.sub K₁,K₃.sub K₂,K₄.sub K₃,K₁.sub K₄⟩

end AdS5CFT4.Perturbative.FourCusp.Tdual
#print axioms AdS5CFT4.Perturbative.FourCusp.Tdual.four_momenta
