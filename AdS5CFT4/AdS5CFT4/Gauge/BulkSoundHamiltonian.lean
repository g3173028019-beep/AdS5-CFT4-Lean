import AdS5CFT4.Gauge.BulkSoundElimination

/-! # Radial Hamiltonian constraint and local invertible reconstruction
The Hamiltonian is the trace Gauss identity (no second radial derivative).
Its two momentum partners plus Z′ form a nonsingular 4×4 system precisely
away from the acoustic apparent divisor. This concerns reconstruction of
the metric potentials, not only existence of a master-field mode. -/
noncomputable section
namespace AdS5CFT4.Gauge.BulkSound.Raw
open Complex Matrix BulkSound Ix
def mixedU (u:ℂ) (s d:SJet) (a:Ix) := vi u a*H1 u s d a a/2-vi u a^2*H u s a a*U u a

def ham (w q u:ℂ) (s d:SJet) := -(sum4 fun a=>vi u a*intrinsic w q u s a a)+
  2*u^2*f u*(traceU u*varTr u s d-sum4 (fun a=>kU u a*mixedU u s d a))
def Ec (w q u:ℂ) (s d:SJet) :=
  3*u*f u*d.tt/2+u*(u^2-3)*(d.zz+d.aa)/2+q^2*u*s.tt+
  2*q*u*w*s.tz/f u+u*w^2*s.zz/f u+u*(w^2-q^2*f u)*s.aa/f u

theorem ham_row {u:ℂ} (hu:u≠0) (hf:f u≠0) (w q:ℂ) (s d:SJet) : ham w q u s d=Ec w q u s d := by
  simp [ham,mixedU,intrinsic,sum4,kU,traceU,varTr,vi,U,H1,H,amp,freq,Ec]
  field_simp [hu,hf];unfold f;ring_nf;simp [I_sq];ring

def system (w q u:ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![3*u*f u/2,0,u*(u^2-3)/2,u*(u^2-3)/2;
     0,I*q/2,I*w/2,I*w/2;
     I*q/2,I*w/(2*f u),0,-I*q/2;
     2*q^2*f u,4*w*q,2*w^2,q^2*(2-f u)-w^2]

def components (d:SJet) : Fin 4→ℂ := ![d.tt,d.tz,d.zz,d.aa]
def pack (v:Fin 4→ℂ) : SJet := ⟨v 0,v 1,v 2,v 3⟩
def noD : SJet := ⟨0,0,0,0⟩
def cVec (w q u:ℂ) (s d:SJet) : Fin 4→ℂ := ![Ec w q u s d,E0r w q u s d,E1r w q u s d,Z1 w q u s d]

theorem actual_rows (w q u:ℂ) (s d:SJet) : cVec w q u s d=(system w q u)*ᵥcomponents d+cVec w q u s noD := by
  funext i;fin_cases i <;> simp [cVec,system,components,noD,Ec,E0r,E1r,Z1,Z,soundZ,Matrix.mulVec,dotProduct,Fin.sum_univ_four] <;> ring

theorem det_actual {u:ℂ} (hf:f u≠0) (w q:ℂ) : (system w q u).det= -u*(q^2*(u^2-3)+3*w^2)^2/8 := by
  unfold system;rw [Matrix.det_succ_row_zero];simp [Matrix.det_fin_three,Fin.sum_univ_four,Matrix.submatrix_apply,Fin.succAbove]
  field_simp [hf];unfold f;ring_nf;simp [I_sq];ring

theorem unique_radial_jet {w q u:ℂ} (hu:u≠0) (hf:f u≠0) (hD:q^2*(u^2-3)+3*w^2≠0) (s:SJet) (v:ℂ) :
    ∃! d:SJet,cVec w q u s d= ![0,0,0,v] := by
  have nz:(system w q u).det≠0:=by rw [det_actual hf];exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu) (pow_ne_zero _ hD)) (by norm_num)
  let B:=(system w q u)⁻¹ *ᵥ(![0,0,0,v]-cVec w q u s noD)
  have E : (system w q u)*ᵥB= ![0,0,0,v]-cVec w q u s noD := by
    unfold B;rw [Matrix.mulVec_mulVec,Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr nz),Matrix.one_mulVec]
  refine ⟨pack B,?_,?_⟩
  · change cVec w q u s (pack B)=_
    rw [actual_rows,show components (pack B)=B by funext i;fin_cases i <;> rfl,E];abel
  · intro d hd;rw [actual_rows] at hd
    have e:(system w q u)*ᵥcomponents d= ![0,0,0,v]-cVec w q u s noD := by rw [←hd];abel
    have v:=congrArg (fun v=>(system w q u)⁻¹ *ᵥv) e
    rw [Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr nz),Matrix.one_mulVec] at v
    change components d=B at v;rw [←v];cases d;rfl

#print axioms ham_row
#print axioms unique_radial_jet
end AdS5CFT4.Gauge.BulkSound.Raw
