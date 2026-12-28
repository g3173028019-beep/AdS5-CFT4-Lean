import AdS5CFT4.Moduli.D3PolyakovCigar
import Mathlib.Analysis.SpecialFunctions.Sqrt
/-! Smooth Cartesian orthonormal frame on the actual Euclidean
D3 cigar. The ordinary polar frame rotates once relative to it.
The frame is an explicit smooth function through the center, not
the singular expression e_θ=∂θ/ρ. -/
noncomputable section
namespace AdS5CFT4.Moduli.Polyakov
open Real
open scoped ContDiff

def cartFrame(L H:ℝ)(x u:V2):V2:=
    (Real.sqrt (a L H (normSq x)))⁻¹ • (u+(b L H (normSq x)*dot x u) • x)

theorem frame_radial_dot(L H:ℝ)(x u:V2):
    dot x (cartFrame L H x u)=
      (Real.sqrt (a L H (normSq x)))⁻¹*(1+b L H (normSq x)*normSq x)*dot x u:=by
  simp only [cartFrame,normSq,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem frame_tangent_dot(L H:ℝ)(x u v:V2):
    dot (cartFrame L H x u) (cartFrame L H x v)=
      (Real.sqrt (a L H (normSq x)))⁻¹^2*
        (dot u v+(2*b L H (normSq x)+(b L H (normSq x))^2*normSq x)*dot x u*dot x v):=by
  simp only [cartFrame,normSq,dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem frame_true_isometry{L H:ℝ}(Lp:0<L)(Hp:0<H)(x u v:V2):
    tensor L H x (cartFrame L H x u) (cartFrame L H x v)=dot u v:=by
  let s:=normSq x
  have sp:0≤s:=normSq_nonneg x
  have A:0<a L H s:=physical_a_pos Lp Hp sp
  have W:(Real.sqrt (a L H s))^2=a L H s:=Real.sq_sqrt A.le
  have S:Real.sqrt (a L H s)≠0:=(Real.sqrt_pos.2 A).ne'
  have F:a L H s=1+s*b L H s:=a_exact_factor Lp Hp sp
  have DA:d L H s*a L H s= -(b L H s)*(1+a L H s):=by unfold d;field_simp
  have M:(Real.sqrt (a L H s))⁻¹^2*a L H s=1:=by field_simp;rw [W]
  unfold tensor
  rw [frame_tangent_dot,frame_radial_dot,frame_radial_dot]
  change a L H s*((Real.sqrt (a L H s))⁻¹^2*
      (dot u v+(2*b L H s+(b L H s)^2*s)*dot x u*dot x v))+
    d L H s*((Real.sqrt (a L H s))⁻¹*(1+b L H s*s)*dot x u)*
      ((Real.sqrt (a L H s))⁻¹*(1+b L H s*s)*dot x v)=_
  rw [show 1+b L H s*s=a L H s by rw [F];ring]
  have B:2*b L H s+(b L H s)^2*s+d L H s*a L H s=0:=by
    rw [DA]
    linear_combination -(b L H s)*F
  calc
    _=((Real.sqrt (a L H s))⁻¹^2*a L H s)*
        (dot u v+(2*b L H s+(b L H s)^2*s+d L H s*a L H s)*dot x u*dot x v):=by ring
    _=_:=by rw [M,B];ring

theorem frame_center{L H:ℝ}(Lp:0<L)(Hp:0<H)(u:V2):cartFrame L H 0 u=u:=by
  have A:a L H 0=1:=(physical_cigar_horizon Lp Hp).2.1
  ext i
  simp [cartFrame,normSq,dot,A]

theorem frame_smooth{L H:ℝ}(Lp:0<L)(Hp:0<H)(u:V2)(i:Fin 2):
    ContDiff ℝ ∞ (fun x:V2=>cartFrame L H x u i):=by
  have hR:∀x:V2,radius L H (normSq x)≠0:=fun x=>(physical_radius_pos Lp Hp (normSq_nonneg x)).ne'
  have hA:∀x:V2,0<a L H (normSq x):=fun x=>physical_a_pos Lp Hp (normSq_nonneg x)
  have hD:∀x:V2,4*H*(radius L H (normSq x))^2≠0:=
    fun x=>mul_ne_zero (mul_ne_zero (by norm_num) Hp.ne') (pow_ne_zero 2 (hR x))
  have rS:ContDiff ℝ ∞ (fun x:V2=>radius L H (normSq x)):=by unfold radius normSq dot;fun_prop
  have aS:ContDiff ℝ ∞ (fun x:V2=>a L H (normSq x)):=by
    unfold a;fun_prop (disch:=exact hD)
  have bS:ContDiff ℝ ∞ (fun x:V2=>b L H (normSq x)):=by
    unfold b;fun_prop (disch:=exact hD)
  have qS:ContDiff ℝ ∞ (fun x:V2=>Real.sqrt (a L H (normSq x))):=by
    fun_prop (disch:=first | exact hA | exact fun x=>(hA x).ne')
  have hQ:∀x:V2,Real.sqrt (a L H (normSq x))≠0:=fun x=>(Real.sqrt_pos.2 (hA x)).ne'
  have S:ContDiff ℝ ∞ (fun x:V2=>dot x u):=by unfold dot;fun_prop
  simp only [cartFrame,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  fun_prop (disch:=exact hQ)

def axis0:V2:=![1,0]
def axis1:V2:=![0,1]

theorem frame_linear(L H:ℝ)(x u v:V2)(r s:ℝ):
    cartFrame L H x (r • u+s • v)=r • cartFrame L H x u+s • cartFrame L H x v:=by
  ext i
  simp only [cartFrame,dot,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem actual_polar_frame_rotation(L H:ℝ)(x:V2)(θ:ℝ):
    cartFrame L H x (radial θ)=Real.cos θ • cartFrame L H x axis0+
      Real.sin θ • cartFrame L H x axis1 ∧
    cartFrame L H x (angular 1 θ)=(-Real.sin θ) • cartFrame L H x axis0+
      Real.cos θ • cartFrame L H x axis1:=by
  have R:radial θ=Real.cos θ • axis0+Real.sin θ • axis1:=by
    ext i;fin_cases i <;>simp [axis0,axis1,radial]
  have T:angular 1 θ=(-Real.sin θ) • axis0+Real.cos θ • axis1:=by
    ext i;fin_cases i <;>simp [axis0,axis1,angular]
  exact ⟨by rw [R,frame_linear],by rw [T,frame_linear]⟩

theorem actual_frame_polar_values{L H:ℝ}(Lp:0<L)(Hp:0<H)(ρ θ:ℝ):
    cartFrame L H (point ρ θ) (radial θ)=
      Real.sqrt (a L H (ρ^2)) • radial θ ∧
    cartFrame L H (point ρ θ) (angular 1 θ)=
      (Real.sqrt (a L H (ρ^2)))⁻¹ • angular 1 θ:=by
  obtain ⟨A,B,C,D,E,F⟩:=polar_gram ρ θ
  have U:(Real.sqrt (a L H (ρ^2)))^2=a L H (ρ^2):=Real.sq_sqrt (physical_a_pos Lp Hp (sq_nonneg ρ)).le
  have W:Real.sqrt (a L H (ρ^2))≠0:=(Real.sqrt_pos.2 (physical_a_pos Lp Hp (sq_nonneg ρ))).ne'
  have J:dot (point ρ θ) (angular 1 θ)=0:=by
    simp [point,radial,angular,dot]
    ring
  constructor
  · rw [cartFrame,A,E]
    ext i
    simp only [point,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    field_simp [W]
    rw [U]
    linear_combination -(radial θ i)*a_exact_factor Lp Hp (sq_nonneg ρ)
  · rw [cartFrame,A,J,mul_zero,zero_smul,add_zero]

#print axioms frame_true_isometry
#print axioms frame_smooth
#print axioms actual_polar_frame_rotation
#print axioms actual_frame_polar_values
end AdS5CFT4.Moduli.Polyakov
