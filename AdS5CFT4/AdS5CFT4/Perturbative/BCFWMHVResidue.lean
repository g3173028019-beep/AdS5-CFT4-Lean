import AdS5CFT4.Perturbative.BCFWMHVAdjacent
/-! # The actual adjacent MHV simple pole and internal null momentum.
The tree MHV and three-point anti-MHV normalization are the physical
inputs; pole location and all scalar factors follow from the shifted
actual spinor brackets. No full large-z recursion theorem is used. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BCFW
open Matrix Finset AdS5CFT4.SUSY AdS5CFT4.Perturbative.Dual
open scoped Topology
def poleZ (m:ℕ) (u:Fin (m+3)→Weyl):ℂ:= -edgeA m u/edgeB m u
theorem actual_PT_residue_value (m:ℕ) (u:Fin (m+3)→Weyl)
    (B:edgeB m u≠0) (R:untouched m u≠0) {z:ℂ} (Z:z≠poleZ m u):
    (z-poleZ m u)*shiftedPT m u z=(edgeB m u*untouched m u)⁻¹:=by
  have E:poleZ m u*edgeB m u= -edgeA m u:=div_mul_cancel₀ _ B
  have T:edgeA m u+z*edgeB m u=(z-poleZ m u)*edgeB m u:=by linear_combination E
  unfold shiftedPT
  rw [actual_shiftedDenom,T,mul_assoc]
  field_simp [sub_ne_zero.mpr Z,mul_ne_zero B R]
theorem actual_PT_residue (m:ℕ) (u:Fin (m+3)→Weyl)
    (B:edgeB m u≠0) (R:untouched m u≠0):
    Filter.Tendsto (fun z:ℂ=>(z-poleZ m u)*shiftedPT m u z)
      (𝓝[≠] (poleZ m u)) (𝓝 (edgeB m u*untouched m u)⁻¹):=by
  have E:(fun z:ℂ=>(z-poleZ m u)*shiftedPT m u z)=ᶠ[𝓝[≠] (poleZ m u)]
      (fun _=>(edgeB m u*untouched m u)⁻¹):=by
    filter_upwards [self_mem_nhdsWithin] with z Z
    exact actual_PT_residue_value m u B R Z
  exact tendsto_const_nhds.congr' E.symm
theorem actual_PT_reconstruction (m:ℕ) (u:Fin (m+3)→Weyl)
    (A:edgeA m u≠0) (B:edgeB m u≠0) (R:untouched m u≠0):
    shiftedPT m u 0= -(edgeB m u*untouched m u)⁻¹/(poleZ m u):=by
  unfold shiftedPT poleZ
  rw [actual_shiftedDenom]
  simp only [zero_mul,add_zero]
  field_simp
theorem actual_pair_square (u v a b:Weyl):
    (mom u v+mom a b).det=angle u a*angle v b:=by
  simp [Matrix.det_fin_two,mom,Matrix.vecMulVec,angle]
  ring
theorem pole_outgoing_zero (m:ℕ) (u:Fin (m+3)→Weyl) (B:edgeB m u≠0):
    angle (adj m u (poleZ m u) 0) (u 1)=0:=by
  rw [←orig_one m u,←adj_mid m u _ 1 (by omega) (by omega),actual_outgoing]
  unfold poleZ
  rw [div_mul_cancel₀ _ B]
  ring
theorem actual_collinear_factor (u w:Weyl) (A:w 0≠0) (C:angle u w=0):
    u=(u 0/w 0)•w:=by
  funext α
  fin_cases α
  · simp [Pi.smul_apply,smul_eq_mul,A]
  · change u 1=(u 0/w 0)*w 1
    unfold angle at C
    field_simp [A]
    linear_combination -C
def collinearT (m:ℕ) (u:Fin (m+3)→Weyl):ℂ:=adj m u (poleZ m u) 0 0/u 1 0
theorem actual_pole_collinear (m:ℕ) (u:Fin (m+3)→Weyl) (B:edgeB m u≠0)
    (W:u 1 0≠0):
    adj m u (poleZ m u) 0=collinearT m u•u 1:=
  actual_collinear_factor _ _ W (pole_outgoing_zero m u B)
theorem actual_internal_channel (m:ℕ) (u v:Fin (m+3)→Weyl) (B:edgeB m u≠0)
    (W:u 1 0≠0):
    mom (adj m u (poleZ m u) 0) (v 0)+mom (u 1) (v 1)=
      mom (u 1) (collinearT m u•v 0+v 1):=by
  rw [actual_pole_collinear m u B W]
  ext α d
  simp [mom,Matrix.vecMulVec]
  ring
/-- Three-point all-outgoing orientation: (0,1,-P), with λ_{-P}=λ_P
and ṽ_{-P}=-ṽ_P. The anti-MHV denominator follows from these actual
spinors rather than a little-group guess. -/
theorem antiMHV_brackets (v₀ v₁:Weyl) (t:ℂ):
    angle v₁ (-(t•v₀+v₁))=t*angle v₀ v₁∧
    angle (-(t•v₀+v₁)) v₀=angle v₀ v₁:=by
  constructor <;>simp [angle] <;>ring
theorem antiMHV_scalar (v₀ v₁:Weyl) {t:ℂ} (T:t≠0) (V:angle v₀ v₁≠0):
    (angle v₀ v₁)^4/
      (angle v₀ v₁*angle v₁ (-(t•v₀+v₁))*angle (-(t•v₀+v₁)) v₀)=angle v₀ v₁/t:=by
  rcases antiMHV_brackets v₀ v₁ t with ⟨A,B⟩
  rw [A,B]
  field_simp
end AdS5CFT4.Perturbative.BCFW
#print axioms AdS5CFT4.Perturbative.BCFW.actual_PT_residue
#print axioms AdS5CFT4.Perturbative.BCFW.actual_PT_reconstruction
#print axioms AdS5CFT4.Perturbative.BCFW.actual_internal_channel
#print axioms AdS5CFT4.Perturbative.BCFW.antiMHV_scalar
