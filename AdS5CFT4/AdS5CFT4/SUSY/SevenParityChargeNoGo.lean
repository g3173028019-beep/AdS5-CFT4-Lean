import AdS5CFT4.SUSY.SevenParityPhysicalAction
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Obstruction to a continuous nonplanar odd conserved charge

The three coefficient coordinates below are faithful actual
SU(N) trace states for N≥4. The original one-loop H and literal
trace-transpose parity have already been independently computed.
A putative linear conserved odd charge preserving this block
must kill the existing odd eigenstate at every finite N.
It cannot converge to the actual planar local charge.
-/
noncomputable section
namespace AdS5CFT4.SUSY.SevenParity
open AdS5CFT4.Perturbative Matrix MvPolynomial Filter
open scoped Topology BigOperators

abbrev Coeff := Fin 3 → ℂ
def parity (v:Coeff):Coeff:=![-v 0,v 1,v 2]
def oddVec:Coeff:=![1,0,0]
def evenVec:Coeff:=![0,1,0]

lemma parity_odd : parity oddVec= -oddVec := by
  funext i;fin_cases i <;>simp [parity,oddVec]

lemma H_odd (N:ℂ):matrixH N *ᵥ oddVec=(5*N) • oddVec := by
  funext i;fin_cases i <;>simp [matrixH,oddVec,Matrix.mulVec,dotProduct,Fin.sum_univ_three]

lemma no_even_at_odd_energy (N:ℂ)(v:Coeff)
    (p:parity v=v)(e:matrixH N *ᵥ v=(5*N) • v):v=0 := by
  have P:=congrFun p 0
  change -v 0=v 0 at P
  have X:v 0=0:=by linear_combination -P/2
  have E1:=congrFun e 1
  have E2:=congrFun e 2
  simp [matrixH,Matrix.mulVec,dotProduct,Fin.sum_univ_three] at E1 E2
  have Z:v 2=0:=E1
  have Y:v 1=0:=by linear_combination (E2+(5*N-4*N)*Z)/10
  funext i;fin_cases i <;>simp [X,Y,Z]

abbrev Charge := Coeff →ₗ[ℂ] Coeff
def conserves (N:ℂ)(Q:Charge):Prop :=
  ∀v,Q (matrixH N *ᵥ v)=matrixH N *ᵥ Q v
def parityOdd (Q:Charge):Prop := ∀v,Q (parity v)= -(parity (Q v))

theorem charge_kills_odd (N:ℂ)(Q:Charge)(h:conserves N Q)(p:parityOdd Q):
    Q oddVec=0 := by
  apply no_even_at_odd_energy N
  · have E:=p oddVec
    rw [parity_odd,map_neg,neg_inj] at E
    exact E.symm
  · have E:=h oddVec
    rw [H_odd,map_smul] at E
    exact E.symm

lemma evenVec_ne : evenVec≠0 := by
  intro E
  have H:=congrFun E 1
  norm_num [evenVec] at H

lemma actual_planar_read (N:ℕ):
    SixImpurity.suEval N (planarChargeWord b7-planarChargeWord c7)=state N evenVec := by
  rw [actual_planar_odd_image]
  simp [state,rawState,evenVec]

lemma measured_parity (N:ℕ)(v:Coeff)(X Z:Matrix (Fin N) (Fin N) ℂ)
    (hx:X.trace=0)(hz:Z.trace=0):
    SixImpurity.actualRead X.transpose Z.transpose (state N v)=
      SixImpurity.actualRead X Z (state N (parity v)) := by
  have A:(X.transpose).trace=0:=by simpa using hx
  have B:(Z.transpose).trace=0:=by simpa using hz
  change ((SixImpurity.actualRead X.transpose Z.transpose).comp (SixImpurity.suEval N)) (rawState v)=
    ((SixImpurity.actualRead X Z).comp (SixImpurity.suEval N)) (rawState (parity v))
  rw [SixImpurity.read_comp_su X.transpose Z.transpose A B,SixImpurity.read_comp_su X Z hx hz]
  have RC (U V:Matrix (Fin N) (Fin N) ℂ)(a:ℂ):readAt U V (C a)=a:=by simp [readAt]
  simp only [rawState,map_add,map_mul,RC,reversal_odd,reversal_even,reversal_double,parity]
  simp

/-- No continuous continuation of the selected actual planar odd image.
Only the physical integer ranks N≥4 are required to commute with H.
The claim does not rule out a charge that does not preserve this
operator block or has no planar-continuity property. -/
theorem continuous_charge_image_zero (Q:ℝ→Charge)
    (h:∀ N:ℕ,4≤N→conserves (N:ℂ) (Q ((N:ℝ)⁻¹)))
    (p:∀ N:ℕ,4≤N→parityOdd (Q ((N:ℝ)⁻¹)))
    (ct:ContinuousAt (fun t:ℝ=>Q t oddVec) 0) :
    Q 0 oddVec=0 := by
  have A:Tendsto (fun n:ℕ=>Q ((n:ℝ)⁻¹) oddVec) atTop (𝓝 (Q 0 oddVec)) :=
    ct.tendsto.comp tendsto_inv_atTop_nhds_zero_nat
  have H : (fun n:ℕ=>Q ((n:ℝ)⁻¹) oddVec) =ᶠ[atTop] (fun _=> (0:Coeff)) := by
    filter_upwards [eventually_ge_atTop (4:ℕ)] with n hn
    exact charge_kills_odd n _ (h n hn) (p n hn)
  have B:Tendsto (fun n:ℕ=>Q ((n:ℝ)⁻¹) oddVec) atTop (𝓝 (0:Coeff)):=
    tendsto_const_nhds.congr' H.symm
  exact tendsto_nhds_unique A B

theorem no_continuous_planar_charge (Q:ℝ→Charge)
    (h:∀ N:ℕ,4≤N→conserves (N:ℂ) (Q ((N:ℝ)⁻¹)))
    (p:∀ N:ℕ,4≤N→parityOdd (Q ((N:ℝ)⁻¹)))
    (ct:ContinuousAt (fun t:ℝ=>Q t oddVec) 0) :
    Q 0 oddVec≠evenVec := by
  rw [continuous_charge_image_zero Q h p ct]
  exact Ne.symm evenVec_ne

#print axioms actual_planar_read
#print axioms measured_parity
#print axioms no_continuous_planar_charge
end AdS5CFT4.SUSY.SevenParity
