import AdS5CFT4.Localization.SurfaceBubbleMaster
/-! A genuine selected wrapped F1 probe of the fully backreacted
GW geometry (0805.4199 Sec.4.4). On the 4-dimensional χ/base
submetric, pull back arbitrary transverse tangent and twist.
The full two-dimensional induced determinant loses *both*
warp factor and connection dependence identically. -/
noncomputable section
open Matrix Real Finset
namespace AdS5CFT4.Localization.SurfaceBubbleString
def H(z y:ℝ):ℝ:=sqrt (4*z^2-1)/(2*y)
def ξ(V:Fin 3 → ℝ):Fin 4 → ℝ:=Fin.cases 1 V
def ambient(h:ℝ)(V:Fin 3 → ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
    fun i j=>h*(if i=j ∧ i ≠ 0 then 1 else 0)+h⁻¹*ξ V i*ξ V j

def tangent(η:ℝ)(u:Fin 3 → ℝ)(i:Fin 2):Fin 4 → ℝ:=
    if i=0 then Fin.cases η u else Fin.cases 1 (fun _=>0)

def pull(h:ℝ)(V:Fin 3 → ℝ)(η:ℝ)(u:Fin 3 → ℝ):Matrix (Fin 2) (Fin 2) ℝ:=
    fun i j=>∑p:Fin 4,∑q:Fin 4,tangent η u i p*ambient h V p q*tangent η u j q

def sqLength(u:Fin 3 → ℝ):ℝ:=∑i,u i^2
def dot(u v:Fin 3 → ℝ):ℝ:=∑i,u i*v i
def turn(V:Fin 3 → ℝ)(η:ℝ)(u:Fin 3 → ℝ):ℝ:=η+dot V u

theorem actual_gram(h:ℝ)(V:Fin 3 → ℝ)(η:ℝ)(u:Fin 3 → ℝ):
    pull h V η u 0 0=h*sqLength u+h⁻¹*(turn V η u)^2∧
    pull h V η u 0 1=h⁻¹*turn V η u∧
    pull h V η u 1 0=h⁻¹*turn V η u∧
    pull h V η u 1 1=h⁻¹:=by
  unfold pull ambient ξ tangent sqLength turn dot
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero]
  norm_num
  have E1(w:ℝ)(f:Fin 3 → ℝ):Fin.cases w f (1:Fin 4)=f 0:=rfl
  have E2(w:ℝ)(f:Fin 3 → ℝ):Fin.cases w f (2:Fin 4)=f 1:=rfl
  have E3(w:ℝ)(f:Fin 3 → ℝ):Fin.cases w f (3:Fin 4)=f 2:=rfl
  simp only [E1,E2,E3]
  repeat' constructor <;>ring <;>simp

theorem actual_det(h:ℝ)(V:Fin 3 → ℝ)(η:ℝ)(u:Fin 3 → ℝ)(P:0 < h):
    (pull h V η u).det=sqLength u:=by
  have A:=actual_gram h V η u
  rw [det_fin_two,A.1,A.2.1,A.2.2.1,A.2.2.2]
  field_simp [P.ne']
  <;>ring

def speed(u:Fin 3 → ℝ):ℝ:=sqrt (sqLength u)
theorem speed_nonneg(u:Fin 3 → ℝ):0≤speed u:=sqrt_nonneg _
theorem speed_sq(u:Fin 3 → ℝ):speed u^2=sqLength u:=by unfold speed sqLength;rw [sq_sqrt (sum_nonneg (fun _ _=>sq_nonneg _))]
theorem physical_area(z y:ℝ)(Z:1/2 < z)(Y:0 < y)(V:Fin 3 → ℝ)(η:ℝ)(u:Fin 3 → ℝ):
    sqrt ((pull (H z y) V η u).det)=speed u:=by
  have P:0 < H z y:=by
    unfold H
    apply div_pos (sqrt_pos.mpr ?_) (by positivity)
    nlinarith [sq_nonneg (z-1/2)]
  rw [actual_det _ _ _ _ P]
  rfl

theorem virasoro(h:ℝ)(P:0 < h)(V:Fin 3 → ℝ)(η:ℝ)(u:Fin 3 → ℝ):
    pull h V η u 0 1=0 ∧ pull h V η u 0 0=pull h V η u 1 1 ↔
      turn V η u=0 ∧ sqLength u=(h⁻¹)^2:=by
  have A:=actual_gram h V η u
  rw [A.2.1,A.1,A.2.2.2]
  constructor
  · rintro ⟨E,F⟩
    have K:turn V η u=0:=(mul_eq_zero.mp E).resolve_left (inv_ne_zero P.ne')
    rw [K,zero_pow (by decide:2 ≠ 0),mul_zero,add_zero] at F
    refine ⟨K,?_⟩
    have G:sqLength u=h⁻¹/h:=(eq_div_iff P.ne').2 (by simpa [mul_comm] using F)
    rw [G,div_eq_mul_inv,pow_two]
  · rintro ⟨K,L⟩
    rw [K,L]
    constructor <;>field_simp [P.ne'] <;>ring

#print axioms actual_gram
#print axioms actual_det
#print axioms physical_area
#print axioms virasoro
end AdS5CFT4.Localization.SurfaceBubbleString
