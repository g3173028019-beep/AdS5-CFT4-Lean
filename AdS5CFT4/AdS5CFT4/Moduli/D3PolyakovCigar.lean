import AdS5CFT4.Moduli.D3BlackEinstein
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
/-! Smooth Euclidean time cigar of the actual D3 black-brane
Schwarzschild lapse. Not merely the polar leading cone: the exact
Cartesian two-dimensional tensor is a smooth rational function of
ρ² and extends positively through the would-be horizon. The time
period is the Hawking period β=πL²/H, so a unit Polyakov boundary
has a genuine disk filling at fixed spatial and S5 coordinates. -/
noncomputable section
namespace AdS5CFT4.Moduli.Polyakov
open Real BigOperators Black Matrix
open scoped ContDiff

def c(L H:ℝ):ℝ:=H/L^2
def radius(L H s:ℝ):ℝ:=H+c L H*s
def a(L H s:ℝ):ℝ:=
    (radius L H s+H)*(radius L H s^2+H^2)/(4*H*radius L H s^2)
def b(L H s:ℝ):ℝ:=
    c L H*(radius L H s^2-2*H*radius L H s-H^2)/(4*H*radius L H s^2)
def d(L H s:ℝ):ℝ:= -(b L H s)*(1+a L H s)/a L H s

def κ(L H:ℝ):ℝ:=2*c L H
def β(L H:ℝ):ℝ:=Real.pi*L^2/H

theorem physical_radius_pos{L H s:ℝ}(Lp:0<L)(Hp:0<H)(hs:0≤s):0<radius L H s:=by
  unfold radius c
  positivity

theorem physical_a_pos{L H s:ℝ}(Lp:0<L)(Hp:0<H)(hs:0≤s):0<a L H s:=by
  have P:=physical_radius_pos Lp Hp hs
  unfold a
  positivity

theorem physical_cigar_horizon{L H:ℝ}(Lp:0<L)(Hp:0<H):
    radius L H 0=H ∧ a L H 0=1 ∧ lapseD L H H=2*κ L H:=by
  have Hn:=Hp.ne'
  have Ln:=Lp.ne'
  constructor
  · simp [radius]
  constructor
  · simp only [a,radius,mul_zero,add_zero]
    field_simp
    ring
  · unfold lapseD κ c
    field_simp
    ring

theorem physical_cigar_period{L H:ℝ}(Lp:0<L)(Hp:0<H):
    κ L H*β L H=2*Real.pi:=by
  unfold κ β c
  field_simp

theorem exact_cigar_lapse{L H s:ℝ}(Lp:0<L)(Hp:0<H)(hs:0≤s):
    lapse L H (radius L H s)=4*c L H^2*s*a L H s:=by
  have R:radius L H s≠0:=(physical_radius_pos Lp Hp hs).ne'
  have D:radius L H s-H=c L H*s:=by unfold radius;ring
  calc
    _=(radius L H s-H)*(radius L H s+H)*(radius L H s^2+H^2)/(L^2*radius L H s^2):=by
      unfold lapse;field_simp;ring
    _=_:=by
      rw [D]
      unfold a
      have C:c L H*L^2=H:=by unfold c;field_simp
      field_simp [Hp.ne',Lp.ne',R]
      unfold c;field_simp

theorem a_exact_factor{L H s:ℝ}(Lp:0<L)(Hp:0<H)(hs:0≤s):
    a L H s=1+s*b L H s:=by
  have R:radius L H s≠0:=(physical_radius_pos Lp Hp hs).ne'
  have D:radius L H s-H=c L H*s:=by unfold radius;ring
  unfold a b
  field_simp [Hp.ne',R]
  linear_combination (radius L H s^2-2*H*radius L H s-H^2)*D

theorem cigar_identity{L H s:ℝ}(Lp:0<L)(Hp:0<H)(hs:0≤s):
    a L H s+s*d L H s=(a L H s)⁻¹:=by
  have A: a L H s≠0:=(physical_a_pos Lp Hp hs).ne'
  have E:=a_exact_factor Lp Hp hs
  unfold d
  field_simp [A]
  linear_combination (1+a L H s)*E

abbrev V2:=Fin 2→ℝ
def dot(u v:V2):ℝ:=u 0*v 0+u 1*v 1
def normSq(u:V2):ℝ:=dot u u
def tensor(L H:ℝ)(x u v:V2):ℝ:=
    a L H (normSq x)*dot u v+d L H (normSq x)*dot x u*dot x v

theorem normSq_nonneg(x:V2):0≤normSq x:=by unfold normSq dot;nlinarith [sq_nonneg (x 0),sq_nonneg (x 1)]

theorem tensor_center{L H:ℝ}(Lp:0<L)(Hp:0<H)(u v:V2):
    tensor L H 0 u v=dot u v:=by
  have A: a L H 0=1:=(physical_cigar_horizon Lp Hp).2.1
  simp [tensor,normSq,dot,A]

theorem tensor_smooth{L H:ℝ}(Lp:0<L)(Hp:0<H)(u v:V2):
    ContDiff ℝ ∞ (fun x:V2=>tensor L H x u v):=by
  have hR:∀x:V2,radius L H (normSq x)≠0:=fun x=>(physical_radius_pos Lp Hp (normSq_nonneg x)).ne'
  have hA:∀x:V2,a L H (normSq x)≠0:=fun x=>(physical_a_pos Lp Hp (normSq_nonneg x)).ne'
  have hD:∀x:V2,4*H*(radius L H (normSq x))^2≠0:=
    fun x=>mul_ne_zero (mul_ne_zero (by norm_num) Hp.ne') (pow_ne_zero 2 (hR x))
  have rS:ContDiff ℝ ∞ (fun x:V2=>radius L H (normSq x)):=by
    unfold radius normSq dot
    fun_prop
  have aS:ContDiff ℝ ∞ (fun x:V2=>a L H (normSq x)):=by
    unfold a
    fun_prop (disch:=exact hD)
  have bS:ContDiff ℝ ∞ (fun x:V2=>b L H (normSq x)):=by
    unfold b
    fun_prop (disch:=exact hD)
  have dS:ContDiff ℝ ∞ (fun x:V2=>d L H (normSq x)):=by
    unfold d
    fun_prop (disch:=exact hA)
  unfold tensor
  have S(w:V2):ContDiff ℝ ∞ (fun x:V2=>dot x w):=by unfold dot;fun_prop
  fun_prop

theorem normSq_pos{x:V2}(hx:x≠0):0<normSq x:=by
  have H:0≤normSq x:=normSq_nonneg x
  by_contra! h
  have Z:normSq x=0:=by linarith
  have A:x 0=0:=by unfold normSq dot at Z;nlinarith [sq_nonneg (x 1)]
  have B:x 1=0:=by unfold normSq dot at Z;nlinarith [sq_nonneg (x 0)]
  apply hx;ext i;fin_cases i <;>assumption

theorem dot_gram_bound(x u:V2):(dot x u)^2≤normSq x*normSq u:=by
  simp only [dot,normSq]
  nlinarith [sq_nonneg (x 0*u 1-x 1*u 0)]

theorem tensor_positive{L H:ℝ}(Lp:0<L)(Hp:0<H)(x u:V2)(hu:u≠0):
    0<tensor L H x u u:=by
  have A:=physical_a_pos Lp Hp (normSq_nonneg x)
  have B:=normSq_pos hu
  have ID:=cigar_identity Lp Hp (normSq_nonneg x)
  by_cases h:0≤d L H (normSq x)
  · unfold tensor
    have E:0≤d L H (normSq x)*dot x u*dot x u:=by
      rw [mul_assoc,←pow_two]
      exact mul_nonneg h (sq_nonneg _)
    exact add_pos_of_pos_of_nonneg (mul_pos A B) E
  · have G:=mul_le_mul_of_nonpos_left (dot_gram_bound x u) (le_of_not_ge h)
    calc
      0<(a L H (normSq x))⁻¹*normSq u:=mul_pos (inv_pos.mpr A) B
      _=a L H (normSq x)*normSq u+d L H (normSq x)*(normSq x*normSq u):=by
        rw [←ID];ring
      _≤tensor L H x u u:=by
        unfold tensor normSq at *
        rw [mul_assoc,←pow_two]
        linarith

def radial(θ:ℝ):V2:=![cos θ,sin θ]
def angular(ρ θ:ℝ):V2:=![-ρ*sin θ,ρ*cos θ]
def point(ρ θ:ℝ):V2:=ρ • radial θ

theorem polar_gram(ρ θ:ℝ):
    normSq (point ρ θ)=ρ^2 ∧ dot (radial θ) (radial θ)=1 ∧
      dot (radial θ) (angular ρ θ)=0 ∧ dot (angular ρ θ) (angular ρ θ)=ρ^2 ∧
      dot (point ρ θ) (radial θ)=ρ ∧ dot (point ρ θ) (angular ρ θ)=0:=by
  have E:=Real.sin_sq_add_cos_sq θ
  simp [normSq,dot,point,radial,angular]
  constructor
  · linear_combination ρ^2*E
  constructor
  · linear_combination E
  constructor
  · ring
  constructor
  · linear_combination ρ^2*E
  constructor
  · linear_combination ρ*E
  · ring

theorem physical_polar_metric{L H:ℝ}(Lp:0<L)(Hp:0<H)(ρ θ:ℝ):
    tensor L H (point ρ θ) (radial θ) (radial θ)=(a L H (ρ^2))⁻¹ ∧
    tensor L H (point ρ θ) (angular ρ θ) (angular ρ θ)=ρ^2*a L H (ρ^2) ∧
    tensor L H (point ρ θ) (radial θ) (angular ρ θ)=0:=by
  obtain ⟨A,B,C,D,E,F⟩:=polar_gram ρ θ
  simp only [tensor,A,B,C,D,E,F,mul_one,mul_zero,zero_mul,add_zero,zero_add]
  have U:=cigar_identity Lp Hp (sq_nonneg ρ)
  exact ⟨by nlinarith only [U],by ring,True.intro⟩

theorem exact_original_black_pullback{L H ρ:ℝ}(Lp:0<L)(Hp:0<H)(rp:0<ρ):
    (2*c L H*ρ)^2/lapse L H (radius L H (ρ^2))=(a L H (ρ^2))⁻¹ ∧
    lapse L H (radius L H (ρ^2))/(κ L H)^2=ρ^2*a L H (ρ^2):=by
  rw [exact_cigar_lapse Lp Hp (sq_nonneg ρ)]
  have A: a L H (ρ^2)≠0:=(physical_a_pos Lp Hp (sq_nonneg ρ)).ne'
  have C:c L H≠0:=by unfold c;positivity
  unfold κ
  constructor <;>field_simp [A,C,rp.ne'] <;>ring

#print axioms physical_cigar_period
#print axioms tensor_smooth
#print axioms tensor_positive
#print axioms physical_polar_metric
#print axioms exact_original_black_pullback
end AdS5CFT4.Moduli.Polyakov
