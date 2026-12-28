import AdS5CFT4.Gauge.STUHelicalBFPencil
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
/-! Literal 4×4 spectral determinant compared entry by entry to the
original planar Eq.(5.10). The electric sign convention of that
paper is the decreasing static A_t, which yields positive F_tr.
The old horizon-regular increasing A_t is its sign reversal plus
a constant; the same measured electric magnitude enters this
helicity pencil (simultaneously reversing k exchanges helicities). -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalBF
open Matrix Real AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STURCurrentIR
open scoped BigOperators

def originalPencil(X E:Vec)(m2 k:ℝ):Matrix (Fin 4) (Fin 4) ℝ:=
  !![m2-k^2,-E 2*X 0^2*k,-E 1*X 0^2*k,E 0;
     -E 2*X 1^2*k,m2-k^2,-E 0*X 1^2*k,E 1;
     -E 1*X 2^2*k,-E 0*X 2^2*k,m2-k^2,E 2;
     m2*E 0/X 0^2,m2*E 1/X 1^2,m2*E 2/X 2^2,m2-k^2]

def split(z:Fin 4→ℝ):Vec:=fun i=>z i.castSucc

theorem literal_rows(X E:Vec)(v:Fin 4→ℝ)(m2 k:ℝ):
    (∀i:Fin 3,((originalPencil X E m2 k)*ᵥv) i.castSucc=
       originalTop X E (split v) m2 k (v 3) i) ∧
     ((originalPencil X E m2 k)*ᵥv) 3=originalBottom X E (split v) m2 k (v 3):=by
  constructor
  · intro i
    fin_cases i <;>
      norm_num [originalPencil,originalTop,split,S,mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three] <;>ring
  · norm_num [originalPencil,originalBottom,split,mulVec,dotProduct,Fin.sum_univ_four] <;>ring

theorem actual_X_scalar {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(i:Fin 3):
    Xphys Q h i=exp (lX Q i h):=by
  unfold Xphys lX
  rw [exp_sub,exp_log (Bpos hp qp i)]
  unfold rootP
  rw [←exp_nat_mul]
  congr 2
  norm_num
  ring

def paperA(Q:Charge)(M r:ℝ)(i:Fin 3):ℝ:=sqrt (M*Q i)*w Q r i
theorem paper_electric_jet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(M:ℝ)(i:Fin 3):
    HasDerivAt (fun r=>paperA Q M r i) (-ED Q M 1 r i) r:=by
  apply ((w_jet rp qp i).const_mul (sqrt (M*Q i))).congr_deriv
  unfold ED
  ring
theorem paper_frame_volume {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(M:ℝ):
    exp (U Q M 1 r+V Q M 1 r)=cEF Q r:=by
  unfold U V cEF rootP
  rw [show log (AdS5CFT4.Moduli.STU.D Q M r)/2-log 1-log (P Q r)/3+
      (-log (AdS5CFT4.Moduli.STU.D Q M r)/2+log 1+log r+log (P Q r)/6)=log r-log (P Q r)/6 by ring,
    exp_sub,exp_log rp]

/-- The paper's literal mass determinant is nonzero throughout
the real BF-forbidden *closed* half-line for every finite regular
planar extremal three-charge background. -/
theorem original_determinant_no_BF {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)
    (ext:extremal Q h)(m2 k:ℝ)(BF:m2≤ -1/(4*radius2 Q h)):
    (originalPencil (Xphys Q h) (Ephys Q h) m2 k).det≠0:=by
  intro D0
  obtain ⟨v,V,H⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr D0
  have R:=literal_rows (Xphys Q h) (Ephys Q h) v m2 k
  have T(i:Fin 3):originalTop (Xphys Q h) (Ephys Q h) (split v) m2 k (v 3) i=0:=by
    rw [←R.1 i,H];rfl
  have B:originalBottom (Xphys Q h) (Ephys Q h) (split v) m2 k (v 3)=0:=by
    rw [←R.2,H];rfl
  obtain ⟨Z,H3⟩:=original_no_BF hp qp ext (split v) m2 k (v 3) BF T B
  apply V
  funext i
  fin_cases i
  · exact congrFun Z (0:Fin 3)
  · exact congrFun Z (1:Fin 3)
  · exact congrFun Z (2:Fin 3)
  · exact H3

#print axioms literal_rows
#print axioms actual_X_scalar
#print axioms paper_electric_jet
#print axioms paper_frame_volume
#print axioms original_determinant_no_BF
end AdS5CFT4.Gauge.STUHelicalBF
