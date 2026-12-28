import AdS5CFT4.Moduli.D3ElectromagneticEuler
/-! From the actual potential Bianchi and the explicitly extracted
original DBI bulk Euler coefficients to the nonlinear Hamilton-
Maxwell equations on the regular positive determinant branch. -/
noncomputable section
namespace AdS5CFT4.Moduli.D3BornInfeld
open Gauge UpperHalfPlane Real
open scoped UpperHalfPlane

theorem scalarD_neg {f:Point→ℝ}(hf:ContDiff ℝ 1 f)(μ:Space)(x:Point):
    scalarD (fun p=> -f p) μ x= -scalarD f μ x:=by
  simpa using scalarD_lin (-1) 0 hf (contDiff_const (c:=(0:ℝ))) μ x

theorem truePotentialF_C1 {A:Potential}(A2:PotentialC2 A)(i j:Space):ContDiff ℝ 1 (truePotentialF A i j):=
    (scalarD_C1 (A2 j) i).sub (scalarD_C1 (A2 i) j)
theorem truePotentialF_skew(A:Potential)(i j:Space):truePotentialF A i j=fun p=> -truePotentialF A j i p:=by
  funext p;unfold truePotentialF;ring

theorem e_component(A:Potential)(i:Fin 3):(fun p=>EPotential A p i)=truePotentialF A 0 i.succ:=by
  funext p;exact (actual_potential_F_entries A p).1 i

theorem b_component0(A:Potential):(fun p=>BPotential A p 0)=truePotentialF A 2 3:=by
  funext p;exact (actual_potential_F_entries A p).2.1

theorem b_component1(A:Potential):(fun p=>BPotential A p 1)=truePotentialF A 3 1:=by
  funext p;exact (actual_potential_F_entries A p).2.2.1

theorem b_component2(A:Potential):(fun p=>BPotential A p 2)=truePotentialF A 1 2:=by
  funext p;exact (actual_potential_F_entries A p).2.2.2

theorem E_C1 {A:Potential}(A2:PotentialC2 A):C1Field (EPotential A):=by intro i;rw [e_component];exact truePotentialF_C1 A2 _ _
theorem B_C1 {A:Potential}(A2:PotentialC2 A):C1Field (BPotential A):=by
  intro i;fin_cases i
  · change ContDiff ℝ 1 (fun p=>BPotential A p 0);rw [b_component0];exact truePotentialF_C1 A2 _ _
  · change ContDiff ℝ 1 (fun p=>BPotential A p 1);rw [b_component1];exact truePotentialF_C1 A2 _ _
  · change ContDiff ℝ 1 (fun p=>BPotential A p 2);rw [b_component2];exact truePotentialF_C1 A2 _ _

theorem actual_potential_faraday {A:Potential}(A2:PotentialC2 A)(x:Point):
    dtField (BPotential A) x=curlField (EPotential A) x:=by
  have H(j k:Space):scalarD (truePotentialF A j k) 0 x=
      scalarD (truePotentialF A 0 k) j x-scalarD (truePotentialF A 0 j) k x:=by
    have J:=actual_potential_Bianchi A2 0 j k x
    rw [truePotentialF_skew A k 0,scalarD_neg (truePotentialF_C1 A2 0 k)] at J
    linarith
  funext i;fin_cases i
  · change scalarD (fun p=>BPotential A p 0) 0 x=scalarD (fun p=>EPotential A p 2) 2 x-scalarD (fun p=>EPotential A p 1) 3 x
    rw [b_component0,e_component,e_component];exact H 2 3
  · change scalarD (fun p=>BPotential A p 1) 0 x=scalarD (fun p=>EPotential A p 0) 3 x-scalarD (fun p=>EPotential A p 2) 1 x
    rw [b_component1,e_component,e_component];exact H 3 1
  · change scalarD (fun p=>BPotential A p 2) 0 x=scalarD (fun p=>EPotential A p 1) 1 x-scalarD (fun p=>EPotential A p 0) 2 x
    rw [b_component2,e_component,e_component];exact H 1 2

theorem actual_potential_magnetic_gauss {A:Potential}(A2:PotentialC2 A)(x:Point):divField (BPotential A) x=0:=by
  change scalarD (fun p=>BPotential A p 0) 1 x+scalarD (fun p=>BPotential A p 1) 2 x+
    scalarD (fun p=>BPotential A p 2) 3 x=0
  rw [b_component0,b_component1,b_component2];exact actual_potential_Bianchi A2 1 2 3 x

theorem actual_potential_constitutive(τ:ℍ)(A:Potential)(rad:∀x,0<einsteinRad τ.im (EPotential A x) (BPotential A x)):
    EField τ (potentialD τ A) (BPotential A)=EPotential A:=by
  funext x;exact canonical_left_inverse τ.im_pos τ.re (rad x)

theorem actual_potential_solution(τ:ℍ){A:Potential}(A2:PotentialC2 A)
    (rad:∀x,0<einsteinRad τ.im (EPotential A x) (BPotential A x))
    (hd:C1Field (potentialD τ A))(hh:C1Field (potentialH τ A))
    (Euler:∀x,divField (potentialD τ A) x=0∧EulSpatial (potentialD τ A) (potentialH τ A) x=0):
    ClassicalSolution τ (potentialD τ A) (BPotential A):=by
  have E:=actual_potential_constitutive τ A rad
  have H:HField τ (potentialD τ A) (BPotential A)=potentialH τ A:=rfl
  refine ⟨hd,B_C1 A2,?_,?_,?_,?_,?_,?_⟩
  · rw [E];exact E_C1 A2
  · rw [H];exact hh
  · intro x;rw [H]
    funext i
    have eq:=congrFun (Euler x).2 i
    change dtField (potentialD τ A) x i+curlField (potentialH τ A) x i=0 at eq
    change dtField (potentialD τ A) x i= -curlField (potentialH τ A) x i
    linarith
  · intro x;rw [E];exact actual_potential_faraday A2 x
  · intro x;exact (Euler x).1
  · exact actual_potential_magnetic_gauss A2
#print axioms actual_potential_faraday
#print axioms actual_potential_magnetic_gauss
#print axioms actual_potential_solution
end AdS5CFT4.Moduli.D3BornInfeld
