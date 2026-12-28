import AdS5CFT4.Protected.BoundaryPhotonOnShell
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Original five-dimensional Euclidean Maxwell kinetic
contraction for a unit complex transverse plane wave A₂(z,x)=
Φ(qz)e^(iqx₁), all other A_M=0. Two real sine/cosine modes
are encoded in the single complex mode; the norm is the
per-unit Fourier-mode quadratic density, not a finite integral
over all ℝ⁴. Genuine curl and actual metric determinant. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryPhoton
open Real Complex Matrix Finset
open scoped BigOperators
abbrev Y:=Fin 5→ℝ
abbrev Ix:=Fin 5

def metric(L z:ℝ):Matrix Ix Ix ℝ:=Matrix.diagonal fun _=>(L/z)^2
def metricInv(L z:ℝ):Matrix Ix Ix ℝ:=Matrix.diagonal fun _=>(z/L)^2
def densityMetric(L z:ℝ):ℝ:=sqrt ((metric L z).det)
lemma det_metric(L z:ℝ):(metric L z).det=(L/z)^10:=by
  rw [metric,Matrix.det_diagonal];simp;ring
lemma actual_densityMetric(L z:ℝ)(hL:0<L)(hz:0<z):densityMetric L z=(L/z)^5:=by
  rw [densityMetric,det_metric,show (L/z)^10=((L/z)^5)^2 by ring,sqrt_sq (by positivity)]
lemma actual_metricInverse(L z:ℝ)(hL:0<L)(hz:0<z):metric L z*metricInv L z=1:=by
  rw [metric,metricInv,Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases H:i=j
  · subst j;simp [Matrix.one_apply];field_simp [hL.ne',hz.ne']
  · simp [H,Matrix.one_apply]

def phase(q x:ℝ):ℂ:=Complex.exp ((q*x:ℝ)*Complex.I)
lemma phase_jet(q x:ℝ):HasDerivAt (phase q) ((q:ℂ)*Complex.I*phase q x) x:=by
  unfold phase
  convert (((hasDerivAt_id x).const_mul q).ofReal_comp.mul_const Complex.I).cexp using 1 <;>simp <;>ring
lemma phase_norm(q x:ℝ):‖phase q x‖=1:=by
  unfold phase;rw [Complex.norm_exp_mul_I];simp

def potential(q:ℝ)(p:Y)(i:Ix):ℂ:=if i=2 then (profile q (p 0):ℂ)*phase q (p 1) else 0
def step(p:Y)(m:Ix)(t:ℝ):Y:=fun k=>p k+(if k=m then t else 0)
def coordinatePartial(f:Y→ℂ)(p:Y)(m:Ix):ℂ:=deriv (fun t=>f (step p m t)) 0
def partialProfile(q:ℝ)(p:Y)(m:Ix):ℂ:=if m=0 then (slope q (p 0):ℂ)*phase q (p 1)
  else if m=1 then (profile q (p 0):ℂ)*((q:ℂ)*Complex.I*phase q (p 1)) else 0
lemma actual_potential_jet(q:ℝ)(hq:0<q)(p:Y)(hz:0<p 0)(m i:Ix):
    HasDerivAt (fun t=>potential q (step p m t) i) (if i=2 then partialProfile q p m else 0) 0:=by
  by_cases H:i=2
  · subst i
    by_cases M:m=0
    · subst m
      have J:=((actual_profile_jet hq hz).comp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add (p 0)) (by simp)).ofReal_comp.mul_const (phase q (p 1))
      simpa [potential,step,partialProfile,Function.comp_def] using J
    by_cases N:m=1
    · subst m
      have J:=((phase_jet q (p 1)).scomp_of_eq 0 ((hasDerivAt_id (0:ℝ)).const_add (p 1)) (by simp)).const_mul (profile q (p 0):ℂ)
      simpa [potential,step,partialProfile,Function.comp_def] using J
    · simpa [potential,step,partialProfile,M,N,Ne.symm M,Ne.symm N] using hasDerivAt_const (0:ℝ) ((profile q (p 0):ℂ)*phase q (p 1))
  · simpa [potential,H] using hasDerivAt_const (0:ℝ) (0:ℂ)

def field(q:ℝ)(p:Y)(m n:Ix):ℂ:=coordinatePartial (fun x=>potential q x n) p m-coordinatePartial (fun x=>potential q x m) p n
lemma actual_curl(q:ℝ)(hq:0<q)(p:Y)(hz:0<p 0)(m n:Ix):
    field q p m n=(if n=2 then partialProfile q p m else 0)-(if m=2 then partialProfile q p n else 0):=by
  unfold field coordinatePartial
  rw [(actual_potential_jet q hq p hz m n).deriv,(actual_potential_jet q hq p hz n m).deriv]
lemma partial0_norm(q:ℝ)(p:Y):‖partialProfile q p 0‖^2=(slope q (p 0))^2:=by
  simp [partialProfile,norm_mul,phase_norm,Complex.norm_real,Real.norm_eq_abs,sq_abs]
lemma partial1_norm(q:ℝ)(p:Y):‖partialProfile q p 1‖^2=q^2*(profile q (p 0))^2:=by
  simp [partialProfile,norm_mul,phase_norm,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs];ring
lemma actual_curl_squared(q:ℝ)(hq:0<q)(p:Y)(hz:0<p 0):
    (∑m:Ix,∑n:Ix,‖field q p m n‖^2)=2*((slope q (p 0))^2+q^2*(profile q (p 0))^2):=by
  simp_rw [actual_curl q hq p hz]
  norm_num [Fin.sum_univ_succ,partialProfile]
  have H:=partial0_norm q p
  have K:=partial1_norm q p
  norm_num [partialProfile] at H K
  rw [H,K];ring

def curvedMaxwellDensity(L g q:ℝ)(p:Y):ℝ:=
    densityMetric L (p 0)/(4*g^2)*∑m:Ix,∑n:Ix,
      metricInv L (p 0) m m*metricInv L (p 0) n n*‖field q p m n‖^2

theorem true_Maxwell_actionDensity(L g q:ℝ)(hL:0<L)(hg:0<g)(hq:0<q)(p:Y)(hz:0<p 0):
    curvedMaxwellDensity L g q p=L/(2*g^2)*energy q (p 0):=by
  unfold curvedMaxwellDensity
  simp_rw [metricInv,Matrix.diagonal_apply_eq]
  have H:(∑m:Ix,∑n:Ix,(p 0/L)^2*(p 0/L)^2*‖field q p m n‖^2)=(p 0/L)^4*∑m:Ix,∑n:Ix,‖field q p m n‖^2:=by
    simp only [Finset.mul_sum]
    apply sum_congr rfl;intro m _;apply sum_congr rfl;intro n _;ring
  rw [H,actual_curl_squared q hq p hz,actual_densityMetric L (p 0) hL hz]
  unfold energy;field_simp [hL.ne',hg.ne',hz.ne'];ring
#print axioms actual_potential_jet
#print axioms actual_curl
#print axioms true_Maxwell_actionDensity
end AdS5CFT4.Protected.BoundaryPhoton
