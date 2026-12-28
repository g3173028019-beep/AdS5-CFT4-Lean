import AdS5CFT4.Gauge.BulkSoundHamiltonian
import Mathlib.Topology.Instances.Matrix

/-! # UV-regular reconstruction system for the four sound metric potentials
Remove u from the Hamiltonian row before inverting, so the left endpoint
u=0 is regular for nonlightlike c=w/q. The physical source Z′ supplies
the fourth equation; the other rows explicitly impose Einstein constraints. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex Matrix BulkSound Set Filter
open scoped Topology
abbrev V4:=Fin 4→ℂ
def system0 (w q u:ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![3*f u/2,0,(u^2-3)/2,(u^2-3)/2;
     0,I*q/2,I*w/2,I*w/2;
     I*q/2,I*w/(2*f u),0,-I*q/2;
     2*q^2*f u,4*w*q,2*w^2,q^2*(2-f u)-w^2]
def cSource (w q u:ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-q^2,-2*q*w/f u,-w^2/f u,-(w^2-q^2*f u)/f u;
     0,-I*q*u/f u,-I*u*w/(2*f u),-I*u*w/(2*f u);
     I*q*u/(2*f u),0,0,0;
     4*u*q^2,0,0,-2*u*q^2]

def eM (w q u:ℂ) := (system0 w q u)⁻¹*cSource w q u
def eZ (w q u:ℂ) (z:ℂ) : V4 := (system0 w q u)⁻¹ *ᵥ ![0,0,0,z]
def slope4 (w q u z:ℂ) (h:V4) := (eM w q u)*ᵥh+eZ w q u z

theorem det0 {u:ℂ} (hf:f u≠0) (w q:ℂ) : (system0 w q u).det= -(q^2*(u^2-3)+3*w^2)^2/8 := by
  unfold system0;rw [Matrix.det_succ_row_zero];simp [Matrix.det_fin_three,Fin.sum_univ_four,Matrix.submatrix_apply,Fin.succAbove]
  field_simp [hf];unfold f;ring_nf;simp [I_sq];ring

private theorem solve_aux (w q u v:ℂ) (h d:V4)
    (e:(system0 w q u)*ᵥd=(cSource w q u)*ᵥh+![0,0,0,v]) :
    cVec w q u (pack h) (pack d)= ![0,0,0,v] := by
  funext i;fin_cases i
  · have k:=congrFun e 0
    simp [system0,cSource,Matrix.mulVec,dotProduct,Fin.sum_univ_four] at k
    simp [cVec,pack,Ec]
    linear_combination u*k
  · have k:=congrFun e 1
    simp [system0,cSource,Matrix.mulVec,dotProduct,Fin.sum_univ_four] at k
    change E0r w q u (pack h) (pack d)=0
    unfold E0r pack
    linear_combination k
  · have k:=congrFun e 2
    simp [system0,cSource,Matrix.mulVec,dotProduct,Fin.sum_univ_four] at k
    change E1r w q u (pack h) (pack d)=0
    unfold E1r pack
    linear_combination k
  · have k:=congrFun e 3
    simp [system0,cSource,Matrix.mulVec,dotProduct,Fin.sum_univ_four] at k
    simp [cVec,pack,Z1,Z,soundZ]
    linear_combination k

theorem true_row_solve {w q u:ℂ} (hf:f u≠0) (D:q^2*(u^2-3)+3*w^2≠0) (h:V4) (v:ℂ) :
    cVec w q u (pack h) (pack (slope4 w q u v h))= ![0,0,0,v] := by
  have nz:(system0 w q u).det≠0 := by rw [det0 hf];exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ D)) (by norm_num)
  let d:=slope4 w q u v h
  have e : (system0 w q u)*ᵥd=(cSource w q u)*ᵥh+![0,0,0,v] := by
    unfold d slope4 eM eZ;rw [Matrix.mulVec_add,Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,
      ←Matrix.mul_assoc,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nz),Matrix.one_mul,Matrix.one_mulVec]
  exact solve_aux w q u v h d e


private theorem cont_vec4 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {a b c d:X→Y} (A:Continuous a) (B:Continuous b) (C:Continuous c) (D:Continuous d) :
    Continuous (fun x=>![a x,b x,c x,d x]) := by
  apply continuous_pi;intro i;fin_cases i
  · exact A
  · exact B
  · exact C
  · exact D

private theorem cK {a b:ℝ} {w q:ℂ} (hf:∀t:Icc a b,f (t:ℝ)≠0) :
    Continuous (fun t:Icc a b=>system0 w q (t:ℝ)):=by
  have U:Continuous (fun t:Icc a b=>((t:ℝ):ℂ)):=continuous_ofReal.comp continuous_subtypeVal
  have FV:Continuous (fun t:Icc a b=>f (t:ℝ)):=continuous_const.sub (U.pow 2)
  have IV:Continuous (fun t:Icc a b=>(f (t:ℝ))⁻¹):=FV.inv₀ hf
  have IV2:Continuous (fun t:Icc a b=>(2*f (t:ℝ))⁻¹):=(continuous_const.mul FV).inv₀ (fun t=>mul_ne_zero (by norm_num:(2:ℂ)≠0) (hf t))
  unfold system0;apply Continuous.matrixOf
  apply cont_vec4 <;> apply cont_vec4
  all_goals first | exact continuous_const | (simp only [div_eq_mul_inv];fun_prop) | fun_prop
set_option maxHeartbeats 430000 in
private theorem cS {a b:ℝ} {w q:ℂ} (hf:∀t:Icc a b,f (t:ℝ)≠0) :
    Continuous (fun t:Icc a b=>cSource w q (t:ℝ)):=by
  have U:Continuous (fun t:Icc a b=>((t:ℝ):ℂ)):=continuous_ofReal.comp continuous_subtypeVal
  have FV:Continuous (fun t:Icc a b=>f (t:ℝ)):=continuous_const.sub (U.pow 2)
  have IV:Continuous (fun t:Icc a b=>(f (t:ℝ))⁻¹):=FV.inv₀ hf
  have IV2:Continuous (fun t:Icc a b=>(2*f (t:ℝ))⁻¹):=(continuous_const.mul FV).inv₀ (fun t=>mul_ne_zero (by norm_num:(2:ℂ)≠0) (hf t))
  unfold cSource;apply Continuous.matrixOf
  apply cont_vec4 <;> apply cont_vec4
  all_goals first | exact continuous_const | (simp only [div_eq_mul_inv];fun_prop) | exact (continuous_const.mul U).mul continuous_const
set_option maxHeartbeats 600000 in
theorem matrix0_cont {a b:ℝ} {w q:ℂ} (hf:∀t:Icc a b,f (t:ℝ)≠0)
    (D:∀t:Icc a b,q^2*(((t:ℝ):ℂ)^2-3)+3*w^2≠0) :
    Continuous (fun u:Icc a b=>(system0 w q (u:ℝ))⁻¹) ∧ Continuous (fun u:Icc a b=>cSource w q (u:ℝ)) := by
  have K:=cK (w:=w) (q:=q) hf
  constructor
  · apply continuous_iff_continuousAt.mpr;intro t
    have n:(system0 w q (t:ℝ)).det≠0:=by rw [det0 (hf t)];exact div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ (D t))) (by norm_num)
    have ri : ContinuousAt Ring.inverse (system0 w q (t:ℝ)).det := by simpa only [Ring.inverse_eq_inv'] using (continuousAt_inv₀ n)
    exact (continuousAt_matrix_inv (system0 w q (t:ℝ)) ri).comp (f:=fun z:Icc a b=>system0 w q (z:ℝ)) K.continuousAt
  · exact cS hf

#print axioms true_row_solve
#print axioms det0
end AdS5CFT4.Gauge.BulkSound.Raw
