import AdS5CFT4.Moduli.D3EuclideanFlux
import AdS4CFT3.RoundThreeFrame

/-! Every real Euclidean four-dimensional flux admits a two-plane
orthonormal splitting, including both equal-frequency chiral degeneracies
and zero. Use the old actual quaternionic tangent-frame axes; the new
calculation decomposes the six entries into commuting left/right rotations.
No assumption that the input flux is already in magnetic normal form. -/
noncomputable section
namespace AdS5CFT4.Moduli.Probe4
open Matrix Real Quaternion
open scoped Quaternion Matrix BigOperators
abbrev HP := AdS4CFT3.OneLoop.Frame.H
def qi : HP := AdS4CFT3.OneLoop.Frame.axis 0
def qj : HP := AdS4CFT3.OneLoop.Frame.axis 1

theorem axes : qi*qi= -1 ∧ qj*qi= -qi*qj ∧ ‖qj‖=1 := by
  refine ⟨?_,?_,?_⟩
  · ext <;> norm_num [qi,AdS4CFT3.OneLoop.Frame.axis,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  · ext <;> norm_num [qi,qj,AdS4CFT3.OneLoop.Frame.axis,Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul]
  · have h : Quaternion.normSq qj=1 := by norm_num [Quaternion.normSq_def',qj,AdS4CFT3.OneLoop.Frame.axis]
    rw [Quaternion.normSq_eq_norm_mul_self] at h; nlinarith [norm_nonneg qj]

theorem align_unit {w:HP} (hR:w.re=0) (hw:‖w‖=1) :
    ∃u:HP,‖u‖=1 ∧ u*qi=w*u := by
  have im : w.im=w := by simpa [hR] using Quaternion.re_add_im w
  have sq : w*w= -1 := by
    have e:=Quaternion.im_sq w
    rw [im,Quaternion.normSq_eq_norm_mul_self,hw,one_mul,pow_two] at e
    simpa using e
  by_cases h:w= -qi
  · exact ⟨qj,axes.2.2,by rw [h]; exact axes.2.1⟩
  let v:HP:=1-w*qi
  have nz : v≠0 := by
    intro e; change 1-w*qi=0 at e
    have t:=congrArg (fun q:HP↦q*qi) (sub_eq_zero.mp e)
    simp only [one_mul,mul_assoc,axes.1,mul_neg, mul_one] at t
    exact h (by rw [t]; simp)
  have eqn : v*qi=w*v := by
    unfold v; rw [sub_mul,one_mul,mul_assoc,axes.1,mul_neg,mul_one,mul_sub,mul_one,
      ←mul_assoc,sq,neg_mul,one_mul]; abel
  refine ⟨‖v‖⁻¹ • v,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (norm_pos_iff.mpr nz)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr nz)]
  · rw [smul_mul_assoc,mul_smul_comm,eqn]

theorem align (w:HP) (hw:w.re=0) :
    ∃u:HP,‖u‖=1 ∧ w*u=u*(‖w‖ • qi) := by
  by_cases h:w=0
  · exact ⟨1,norm_one,by simp [h]⟩
  let v:HP:=‖w‖⁻¹ • w
  have p:=norm_pos_iff.mpr h
  have nv : ‖v‖=1 := by simp [v,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr p),p.ne']
  have rv : v.re=0 := by simp [v,hw]
  obtain ⟨u,hu,ue⟩:=align_unit rv nv
  refine ⟨u,hu,?_⟩
  have he:=congrArg (fun q:HP↦‖w‖ • q) ue
  simpa [v,smul_mul_assoc,mul_smul_comm,smul_smul,p.ne'] using he.symm

def orthFrame (u v:HP) (hu:‖u‖=1) (hv:‖v‖=1) : HP ≃ₗᵢ[ℝ] HP where
  toFun q:=u*q*v⁻¹
  invFun q:=u⁻¹*q*v
  map_add' x y:=by simp [mul_add,add_mul]
  map_smul' a x:=by simp [mul_smul_comm,smul_mul_assoc]
  left_inv q:=by
    have a:u≠0:=by intro h; simp [h] at hu
    have b:v≠0:=by intro h; simp [h] at hv
    simp [mul_assoc,a,b]
  right_inv q:=by
    have a:u≠0:=by intro h; simp [h] at hu
    have b:v≠0:=by intro h; simp [h] at hv
    simp [mul_assoc,a,b]
  norm_map' q:=by simp [norm_mul,hu,hv]

def leftPart (F:F2) : HP := ⟨0,(-F.f01-F.f23)/2,(-F.f02+F.f13)/2,(-F.f03-F.f12)/2⟩
def rightPart (F:F2) : HP := ⟨0,(-F.f01+F.f23)/2,(-F.f02-F.f13)/2,(-F.f03+F.f12)/2⟩
def actF (F:F2) (q:HP) := leftPart F*q+q*rightPart F
def coords (q:HP) : Fin 4→ℝ := ![q.re,q.imI,q.imJ,q.imK]
theorem acts_as_matrix (F:F2) (q:HP) : coords (actF F q)=F.matrix *ᵥ coords q := by
  funext i; fin_cases i <;> simp [actF,coords,F2.matrix,leftPart,rightPart,mulVec,dotProduct,Fin.sum_univ_succ,
    Quaternion.re_mul,Quaternion.imI_mul,Quaternion.imJ_mul,Quaternion.imK_mul] <;> ring

def freqA (F:F2) := -‖leftPart F‖-‖rightPart F‖
def freqB (F:F2) := -‖leftPart F‖+‖rightPart F‖

theorem rotation_to_two_planes (F:F2) :
    ∃ (U:HP ≃ₗᵢ[ℝ] HP), ∀q:HP, actF F (U q)=U (actF (planarF (freqA F) (freqB F)) q) := by
  obtain ⟨u,hu,eu⟩:=align (leftPart F) rfl
  obtain ⟨v,hv,ev⟩:=align (rightPart F) rfl
  let l:=‖leftPart F‖; let r:=‖rightPart F‖
  refine ⟨orthFrame u v hu hv,?_⟩
  have lp : leftPart (planarF (-l-r) (-l+r))=l • qi := by
    ext <;> simp [leftPart,planarF,qi,AdS4CFT3.OneLoop.Frame.axis] <;> ring
  have rp : rightPart (planarF (-l-r) (-l+r))=r • qi := by
    ext <;> simp [rightPart,planarF,qi,AdS4CFT3.OneLoop.Frame.axis] <;> ring
  have vne : v≠0 := by intro e; simp [e] at hv
  have iv : v⁻¹*rightPart F=(r • qi)*v⁻¹ := by
    have e:=congrArg (fun q:HP↦v⁻¹*q*v⁻¹) ev
    simpa [r,mul_assoc,vne] using e
  intro q
  change leftPart F*(u*q*v⁻¹)+(u*q*v⁻¹)*rightPart F =
    u*(leftPart (planarF (-l-r) (-l+r))*q+q*rightPart (planarF (-l-r) (-l+r)))*v⁻¹
  rw [lp,rp,mul_add,add_mul]
  have el : leftPart F*u=u*(l • qi) := eu
  rw [show leftPart F*(u*q*v⁻¹)=(leftPart F*u)*(q*v⁻¹) by simp [mul_assoc],el]
  simp only [mul_assoc,iv]

#print axioms acts_as_matrix
#print axioms rotation_to_two_planes
end AdS5CFT4.Moduli.Probe4
