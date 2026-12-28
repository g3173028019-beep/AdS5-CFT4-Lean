import AdS5CFT4.SUSY.RadialDuhamelPhysical
import Mathlib.Analysis.Complex.RealDeriv
/-! Actual regulated reflection-channel radial two-point transfer
at arbitrary finite coupling. The derivative includes both
source-vector derivatives and the independently measured
noncommuting Duhamel marginal insertion. No gap needed. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialDuhamel
open NormedSpace BigOperators Matrix FiniteSchur
open scoped Matrix.Norms.Operator
variable {I:Type*}[Fintype I][DecidableEq I]

def transferEntryCLM(i j:Option I):HMat I→L[ℝ]ℂ where
  toLinearMap:={
    toFun:=fun Q=>Q i j
    map_add':=by intro Q R;rfl
    map_smul':=by intro r Q;rfl}
  cont:=continuous_apply_apply i j

def physicalRadialSource(H:ℝ→HMat I)(v:ℝ→Option I→ℂ)(τ t:ℝ):ℂ:=
  mixedRead (v t) (physicalRadial H τ t) (v t)

def physicalRadialSourceJet(H:ℝ→HMat I)(C:HMat I)(v:ℝ→Option I→ℂ)(w:Option I→ℂ)(τ t:ℝ):ℂ:=
  mixedRead w (physicalRadial H τ t) (v t)+
  mixedRead (v t) ((2*Real.pi^2*τ:ℝ) • insert (-τ • H t) C (-τ • H t)) (v t)+
  mixedRead (v t) (physicalRadial H τ t) w

theorem actual_regulated_radial_source_derivative(H:ℝ→HMat I)(C:HMat I)(v:ℝ→Option I→ℂ)
    (w:Option I→ℂ)(τ t:ℝ)
    (dH:∀i j,HasDerivAt (fun s=>H s i j) (marginalMatrix C i j) t)
    (dv:∀i,HasDerivAt (fun s=>v s i) (w i) t):
    HasDerivAt (physicalRadialSource H v τ) (physicalRadialSourceJet H C v w τ t) t:=by
  let D:=(2*Real.pi^2*τ:ℝ) • insert (-τ • H t) C (-τ • H t)
  have M:=actual_radial_marginal_derivative H C τ t dH
  have E(i j:Option I):HasDerivAt (fun s=>physicalRadial H τ s i j) (D i j) t:=
    (transferEntryCLM i j).hasFDerivAt.comp_hasDerivAt t M
  have V(i:Option I):HasDerivAt (fun s=>star (v s i)) (star (w i)) t:=
    (Complex.conjCLE:ℂ→L[ℝ]ℂ).hasFDerivAt.comp_hasDerivAt t (dv i)
  have R(i j:Option I):HasDerivAt (fun s=>star (v s i)*physicalRadial H τ s i j*v s j)
    (star (w i)*physicalRadial H τ t i j*v t j+
      star (v t i)*D i j*v t j+star (v t i)*physicalRadial H τ t i j*w j) t:=by
    convert ((V i).mul (E i j)).mul (dv j) using 1
    simp only [Pi.mul_apply]
    ring
  have S:=HasDerivAt.sum (u:=Finset.univ) (fun i _=>HasDerivAt.sum (u:=Finset.univ) (fun j _=>R i j))
  unfold physicalRadialSource physicalRadialSourceJet mixedRead overlap
  convert S using 1
  · funext s
    simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum,Finset.sum_apply]
    apply Finset.sum_congr rfl;intro i _
    apply Finset.sum_congr rfl;intro j _
    ring
  · simp only [Matrix.mulVec,dotProduct,Pi.star_apply,Finset.mul_sum,Finset.sum_add_distrib,D]
    ring_nf

lemma actual_radial_hermitian(H:ℝ→HMat I)(τ t:ℝ)(h:(H t).IsHermitian):
    (physicalRadial H τ t).IsHermitian:=by
  unfold physicalRadial
  apply Matrix.IsHermitian.exp
  change star (-τ • H t)=-τ • H t
  have Q:star (H t)=H t:=h
  rw [star_smul,star_trivial,Q]

theorem actual_radial_source_real_flow(H:ℝ→HMat I)(C:HMat I)(v:ℝ→Option I→ℂ)
    (w:Option I→ℂ)(τ t:ℝ)(h:(H t).IsHermitian)
    (dH:∀i j,HasDerivAt (fun s=>H s i j) (marginalMatrix C i j) t)
    (dv:∀i,HasDerivAt (fun s=>v s i) (w i) t):
    HasDerivAt (fun s=>(physicalRadialSource H v τ s).re)
      (2*(mixedRead (v t) (physicalRadial H τ t) w).re+
      (mixedRead (v t) ((2*Real.pi^2*τ:ℝ) • insert (-τ • H t) C (-τ • H t)) (v t)).re) t:=by
  have J:HasDerivAt (fun s=>(physicalRadialSource H v τ s).re)
      (physicalRadialSourceJet H C v w τ t).re t:=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (actual_regulated_radial_source_derivative H C v w τ t dH dv)
  have K:= (actual_radial_hermitian H τ t h).star_dotProduct_mulVec_comm (v t) w
  change star (mixedRead (v t) (physicalRadial H τ t) w)=mixedRead w (physicalRadial H τ t) (v t) at K
  unfold physicalRadialSourceJet at J
  rw [←K] at J
  convert J using 1
  simp [Complex.star_def]
  ring

#print axioms actual_regulated_radial_source_derivative
#print axioms actual_radial_source_real_flow
end AdS5CFT4.SUSY.RadialDuhamel
