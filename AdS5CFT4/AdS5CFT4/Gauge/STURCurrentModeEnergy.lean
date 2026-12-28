import AdS5CFT4.Gauge.STURCurrentModeMetric
import AdS5CFT4.Gauge.KIScalarAllWork
/-! Actual all-source coupled homogeneous complex canonical wave
system. The induced gravitational mass is positive rank one. The
cross terms cancel only after summing all three physical currents.
This energy identity uses no diagonalization into decoupled modes. -/
set_option autoImplicit false
noncomputable section
namespace AdS5CFT4.Gauge.STURCurrentMode
open Real Complex Filter Set Finset AdS5CFT4.Moduli.STU
open AdS5CFT4.Gauge.KIAll (absSq absSq_nonneg absSq_eq_zero)
open scoped Topology ComplexConjugate BigOperators

abbrev CVec:=Fin 3→ℂ
def overlapC(Q:Charge)(u:CVec):ℂ:=∑i:Fin 3,(sqrt (Q i):ℂ)*u i

structure Canonical(Q:Charge)(h:ℝ)(s:ℂ) where
  U:ℝ→CVec
  J:ℝ→CVec
  uJet:∀y∈exterior,∀i:Fin 3,HasDerivAt (fun z=>U z i) ((K Q h y i:ℂ)⁻¹*J y i) y
  jJet:∀y∈exterior,∀i:Fin 3,HasDerivAt (fun z=>J z i)
    ((W Q h y i:ℂ)*s^2*U y i+(mass Q h y:ℂ)*(sqrt (Q i):ℂ)*overlapC Q (U y)) y

def workC {Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s)(y:ℝ):ℂ:=
  ∑i:Fin 3,conj (m.U y i)*m.J y i
def work {Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s)(y:ℝ):ℝ:=(conj s*workC m y).re
def legDensity {Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s)(y:ℝ)(i:Fin 3):ℝ:=
  (K Q h y i)⁻¹*absSq (m.J y i)+W Q h y i*absSq s*absSq (m.U y i)
def density {Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s)(y:ℝ):ℝ:=
  s.re*((∑i:Fin 3,legDensity m y i)+mass Q h y*absSq (overlapC Q (m.U y)))

theorem actual_leg_jet {Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s){y:ℝ}
    (hy:y∈exterior)(i:Fin 3):
    HasDerivAt (fun z=>conj (m.U z i)*m.J z i)
      (((K Q h y i)⁻¹:ℂ)*(absSq (m.J y i):ℂ)+
        (W Q h y i:ℂ)*s^2*(absSq (m.U y i):ℂ)+
        (mass Q h y:ℂ)*(sqrt (Q i):ℂ)*conj (m.U y i)*overlapC Q (m.U y)) y:=by
  have U:=conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt y (m.uJet y hy i)
  apply (U.mul (m.jJet y hy i)).congr_deriv
  change conj ((K Q h y i:ℂ)⁻¹*m.J y i)*m.J y i+conj (m.U y i)*
    ((W Q h y i:ℂ)*s^2*m.U y i+(mass Q h y:ℂ)*(sqrt (Q i):ℂ)*overlapC Q (m.U y))=_
  rw [map_mul,map_inv₀,Complex.conj_ofReal]
  have A:=AdS5CFT4.Gauge.KIAll.General.conj_sq (m.J y i)
  have B:=AdS5CFT4.Gauge.KIAll.General.conj_sq (m.U y i)
  calc
    _=((K Q h y i)⁻¹:ℂ)*(conj (m.J y i)*m.J y i)+
      (W Q h y i:ℂ)*s^2*(conj (m.U y i)*m.U y i)+
      (mass Q h y:ℂ)*(sqrt (Q i):ℂ)*conj (m.U y i)*overlapC Q (m.U y):=by push_cast;ring
    _=_:=by rw [A,B]

theorem actual_total_jet {Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s){y:ℝ}
    (hy:y∈exterior):
    HasDerivAt (workC m)
      ((∑i:Fin 3,(((K Q h y i)⁻¹:ℂ)*(absSq (m.J y i):ℂ)+
         (W Q h y i:ℂ)*s^2*(absSq (m.U y i):ℂ)))+
        (mass Q h y:ℂ)*(absSq (overlapC Q (m.U y)):ℂ)) y:=by
  have D:=((actual_leg_jet m hy 0).add (actual_leg_jet m hy 1)).add (actual_leg_jet m hy 2)
  have A:=AdS5CFT4.Gauge.KIAll.General.conj_sq (overlapC Q (m.U y))
  unfold workC
  rw [←A]
  simp [Fin.sum_univ_three] at D ⊢
  apply D.congr_deriv
  unfold overlapC
  simp only [Fin.sum_univ_three,map_add,map_mul,Complex.conj_ofReal]
  ring

theorem actual_positive_work {Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s){y:ℝ}
    (hy:y∈exterior): HasDerivAt (work m) (density m y) y:=by
  apply (reCLM.hasFDerivAt.comp_hasDerivAt y ((actual_total_jet m hy).const_mul (conj s))).congr_deriv
  unfold density legDensity absSq
  simp [Fin.sum_univ_three,Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,
    Complex.conj_re,Complex.conj_im,pow_two]
  ring

theorem positive_density {Q:Charge}{h:ℝ}{s:ℂ}(m:Canonical Q h s)
    (hp:0<h)(qp:∀i,0≤Q i)(temp:0<2+STUTensor.s1 Q h-STUTensor.s3 Q h)
    (sp:0<s.re){y:ℝ}(hy:y∈exterior):
    0≤density m y ∧ (density m y=0→∀i:Fin 3,m.U y i=0 ∧ m.J y i=0):=by
  have S:0<absSq s:=by unfold absSq;exact add_pos_of_pos_of_nonneg (sq_pos_of_pos sp) (sq_nonneg _)
  have P(i:Fin 3):=physical_positive hp qp temp hy i
  have L(i:Fin 3):0≤legDensity m y i:=by
    unfold legDensity
    exact add_nonneg (mul_nonneg (inv_pos.mpr (P i).1).le (absSq_nonneg _))
      (mul_nonneg (mul_nonneg (P i).2.1.le S.le) (absSq_nonneg _))
  have Z:0≤mass Q h y*absSq (overlapC Q (m.U y)):=mul_nonneg (P 0).2.2.le (absSq_nonneg _)
  have A:0≤∑i:Fin 3,legDensity m y i:=Finset.sum_nonneg (fun i _=>L i)
  refine ⟨mul_nonneg sp.le (add_nonneg A Z),?_⟩
  intro E i
  unfold density at E
  have H: (∑i:Fin 3,legDensity m y i)+mass Q h y*absSq (overlapC Q (m.U y))=0:=
    (mul_eq_zero.mp E).resolve_left sp.ne'
  have B:∑i:Fin 3,legDensity m y i=0:=by linarith
  have I:legDensity m y i≤∑j:Fin 3,legDensity m y j:=
    Finset.single_le_sum (fun j _=>L j) (mem_univ i)
  have E0:legDensity m y i=0:=le_antisymm (by rw [B] at I;exact I) (L i)
  unfold legDensity at E0
  have X:0<(K Q h y i)⁻¹:=inv_pos.mpr (P i).1
  have Y:0<W Q h y i*absSq s:=mul_pos (P i).2.1 S
  have T:W Q h y i*absSq s*absSq (m.U y i)=0:=by
    linarith [mul_nonneg X.le (absSq_nonneg (m.J y i)),mul_nonneg Y.le (absSq_nonneg (m.U y i))]
  have R:(K Q h y i)⁻¹*absSq (m.J y i)=0:=by linarith
  exact ⟨absSq_eq_zero ((mul_eq_zero.mp T).resolve_left Y.ne'),
    absSq_eq_zero ((mul_eq_zero.mp R).resolve_left X.ne')⟩

#print axioms actual_total_jet
#print axioms actual_positive_work
#print axioms positive_density
end AdS5CFT4.Gauge.STURCurrentMode
