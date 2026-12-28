import AdS5CFT4.Moduli.D3ProductRicci
import AdS5CFT4.Moduli.D3RRStress

/-! Pseudo-orthonormal basis at *every* point of the D3 throat patch.
The AdS vectors come from the physical Poincaré metric embedding; on S⁵
use an actual orthonormal basis of the tangent orthogonal complement
at the given unit vector. The signatures are not postulated Ricci data. -/
noncomputable section
namespace AdS5CFT4.Moduli.IIB
open Matrix Real Submodule
open scoped BigOperators
open AdS5CFT4.Perturbative.Penrose

def B (i:Fin 5) : Four := fun j↦if j.val=i.val then 1 else 0
def rad (i:Fin 5) : ℝ := if i=4 then 1 else 0
def flat5 (i j:Fin 5) : ℝ := if i=j then (if i=0 then -1 else 1) else 0
def AF (L z:ℝ) (x:Four) (i:Fin 5) := pvel z x (z/L*rad i) (mix (z/L) 0 (B i) 0)

theorem flat5_calc (i j:Fin 5) : minkowski4 (B i) (B j)+rad i*rad j=flat5 i j := by
  fin_cases i <;> fin_cases j <;> norm_num [minkowski4,B,rad,flat5,Fin.sum_univ_succ]

theorem pvel_tangent {z:ℝ} (hz:z≠0) (x:Four) (h:ℝ) (v:Four) :
    amb (poinc z x) (pvel z x h v)=0 := by
  unfold poinc pvel amb; rw [eta_mix]; simp; field_simp <;> ring

theorem ads_frame {L z:ℝ} (hL:0<L) (hz:0<z) (x:Four) (i j:Fin 5) :
    L^2*amb (AF L z x i) (AF L z x j)=flat5 i j := by
  rw [AF,AF,poinc_metric hz.ne',eta_mix]
  rw [←flat5_calc]; simp; field_simp <;> ring

abbrev ST (ω:FiveSphere) := (ℝ ∙ (ω:D3Transverse))ᗮ
def tangentON (ω:FiveSphere) : OrthonormalBasis (Fin 5) ℝ (ST ω) := by
  letI : Fact (Module.finrank ℝ D3Transverse=5+1) := ⟨by simp⟩
  apply OrthonormalBasis.fromOrthogonalSpanSingleton
  intro h
  have := norm_eq_of_mem_sphere ω
  simp [h] at this

def SF (L:ℝ) (ω:FiveSphere) (i:Fin 5) : D3Transverse := L⁻¹ • ((tangentON ω i : ST ω):D3Transverse)
theorem SF_tangent (L:ℝ) (ω:FiveSphere) (i:Fin 5) : sphereTangent ω (SF L ω i) := by
  have h := (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (tangentON ω i).property
  simp [sphereTangent,SF,real_inner_smul_right,h]

theorem sphere_frame {L:ℝ} (hL:0<L) (ω:FiveSphere) (i j:Fin 5) :
    L^2*inner ℝ (SF L ω i) (SF L ω j) = if i=j then 1 else 0 := by
  have b:inner ℝ ((tangentON ω i:ST ω):D3Transverse) ((tangentON ω j:ST ω):D3Transverse)=if i=j then 1 else 0 :=
    (orthonormal_iff_ite.mp (tangentON ω).orthonormal) i j
  simp [SF,real_inner_smul_left,real_inner_smul_right,b]; field_simp

theorem block_ricci {L z:ℝ} (hL:0<L) (hz:0<z) (x:Four) (ω:FiveSphere) (i j:Fin 5) :
    quadricRicci adsSign (-1) (ambientCoords (poinc z x)) (ambientCoords (AF L z x i)) (ambientCoords (AF L z x j))=
      -(4/L^2)*flat5 i j ∧
    quadricRicci sphereSign 1 (fun k↦(ω:D3Transverse) k) (fun k↦SF L ω i k) (fun k↦SF L ω j k)=
      (4/L^2)*(if i=j then 1 else 0) := by
  have s:=two_factors (poinc_quadric hz.ne' x) (AF L z x i) (AF L z x j)
    (pvel_tangent hz.ne' _ _ _) (pvel_tangent hz.ne' _ _ _) ω (SF L ω i) (SF L ω j)
    (SF_tangent ..) (SF_tangent ..) hL
  rw [ads_frame hL hz,sphere_frame hL] at s
  simpa only [neg_div] using s

#print axioms block_ricci
end AdS5CFT4.Moduli.IIB
