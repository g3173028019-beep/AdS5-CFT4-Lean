import AdS5CFT4.Moduli.CoulombThresholdDirection
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! Existence of an actual real orthonormal six-frame with first
axis the longitudinal root. Its other five columns are physical
canonically normalized massive scalar polarizations. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombThreshold
open StaticForce Finset Real
open scoped BigOperators InnerProductSpace
abbrev FullScalarFrame:=OrthonormalBasis (Fin 6) ℝ D3Transverse
def adapted(d:RealSix)(b:FullScalarFrame):Prop:=b 0=scalarCoordinates (unitD d)
def mode(b:FullScalarFrame)(j:Fin 5):RealSix:=fun I=>b j.succ I
def coefficient(b:FullScalarFrame)(u:RealSix)(j:Fin 5):ℝ:=dot (mode b j) u
theorem scalar_inner(u v:RealSix):inner ℝ (scalarCoordinates u) (scalarCoordinates v)=dot u v:=by
 rw [PiLp.inner_apply]
 simp [scalarCoordinates,dot,Real.inner_apply,mul_comm]
theorem frame_inner(b:FullScalarFrame)(j:Fin 6)(u:RealSix):
 inner ℝ (b j) (scalarCoordinates u)=dot (fun I=>b j I) u:=by
 rw [PiLp.inner_apply]
 simp [scalarCoordinates,dot,Real.inner_apply,mul_comm]
theorem actual_adapted_frame{d:RealSix}(hd:d≠0):∃b:FullScalarFrame,adapted d b:=by
 let w:=scalarCoordinates (unitD d)
 have H:inner ℝ w w=1:=by rw [scalar_inner,unitD_sq hd]
 have orth:Orthonormal ℝ (({0}:Set (Fin 6)).domRestrict (fun _=>w)):=by
  rw [orthonormal_iff_ite]
  intro i j
  have E:i=j:=Subsingleton.elim _ _
  subst j
  change inner ℝ w w=if i=i then 1 else 0
  rw [if_pos rfl,H]
 have dim:Module.finrank ℝ D3Transverse=Fintype.card (Fin 6):=finrank_euclideanSpace
 obtain ⟨b,hb⟩:=Orthonormal.exists_orthonormalBasis_extension_of_card_eq dim orth
 exact ⟨b,hb 0 (by simp)⟩
theorem mode_transverse{d:RealSix}{b:FullScalarFrame}(A:adapted d b)(j:Fin 5):
 dot (unitD d) (mode b j)=0:=by
 unfold adapted at A
 have H:=b.inner_eq_zero ((Fin.succ_ne_zero j).symm)
 rw [A,real_inner_comm,frame_inner] at H
 rw [symmetric_dot]
 exact H
theorem mode_orthonormal (b:FullScalarFrame)(i j:Fin 5):
 dot (mode b i) (mode b j)=if i=j then 1 else 0:=by
 have E:scalarCoordinates (mode b j)=b j.succ:=by ext I;rfl
 change dot (fun I=>b i.succ I) (mode b j)=_
 rw [←frame_inner,E,b.inner_eq_ite]
 simp
theorem mode_complex_transverse{d:RealSix}{b:FullScalarFrame}(A:adapted d b)(j:Fin 5):
 longitudinal (unitD d) (fun I=>(mode b j I:ℂ))=0:=by
 have H:=mode_transverse A j
 unfold dot at H
 unfold longitudinal
 simp only [←Complex.ofReal_mul,←Complex.ofReal_sum,H,Complex.ofReal_zero]
theorem mode_true_eigen{d:RealSix}(hd:d≠0){b:FullScalarFrame}(A:adapted d b)(j:Fin 5):
 AdS5CFT4.Moduli.rootMass d (fun I=>(mode b j I:ℂ))=fun I=>(massSq d:ℂ)*(mode b j I:ℂ):=by
 apply root_mass_transverse
 have E:(longitudinal d (fun I=>(mode b j I:ℂ)))=
   (Real.sqrt (massSq d):ℂ)*longitudinal (unitD d) (fun I=>(mode b j I:ℂ)):=by
  unfold longitudinal
  rw [mul_sum]
  apply sum_congr rfl
  intro I _
  have H:(Real.sqrt (massSq d):ℝ)≠0:=(Real.sqrt_pos.mpr (mass_pos hd)).ne'
  have R:d I=Real.sqrt (massSq d)*unitD d I:=by unfold unitD;field_simp [H]
  change (d I:ℂ)*(mode b j I:ℂ)=(Real.sqrt (massSq d):ℂ)*((unitD d I:ℂ)*(mode b j I:ℂ))
  rw [R]
  push_cast
  ring
 rw [E,mode_complex_transverse A,mul_zero]
theorem actual_frame_parseval{d:RealSix}(hd:d≠0){b:FullScalarFrame}(A:adapted d b)(u:RealSix):
 (∑j:Fin 5,coefficient b u j^2)=massSq (orthPart d u):=by
 have H:(∑i:Fin 6,(dot (fun I=>b i I) u)^2)=massSq u:=by
  calc
   _=∑i:Fin 6,inner ℝ (scalarCoordinates u) (b i)*inner ℝ (b i) (scalarCoordinates u):=by
    apply sum_congr rfl;intro i _
    have P:=frame_inner b i u
    have Q:inner ℝ (scalarCoordinates u) (b i)=dot (fun I=>b i I) u:=(real_inner_comm _ _).trans P
    rw [P,Q,pow_two]
   _=inner ℝ (scalarCoordinates u) (scalarCoordinates u):=b.sum_inner_mul_inner _ _
   _=massSq u:=by rw [scalar_inner,dot_self_mass]
 rw [Fin.sum_univ_succ] at H
 have E:dot (fun I=>b 0 I) u=dot (unitD d) u:=by rw [A];rfl
 rw [E] at H
 rw [orthPart_sq hd]
 unfold coefficient mode
 linarith only [H]
#print axioms actual_adapted_frame
#print axioms mode_true_eigen
#print axioms actual_frame_parseval
end AdS5CFT4.Moduli.CoulombThreshold
