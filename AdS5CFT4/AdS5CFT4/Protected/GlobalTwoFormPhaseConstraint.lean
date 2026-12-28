import AdS5CFT4.Protected.GlobalTwoFormPhysical
/-! Arbitrary complex amplitude on the genuine smooth radial seed,
with the nondynamical time component retained. The full first-order
equation implies the phase-space oscillator flow, not just a guessed
mode frequency. -/
noncomputable section
namespace AdS5CFT4.Protected.GlobalTwoForm
open Complex
open AdS5CFT4.Protected.KK.ThreeForm (Slot Coeff)

def ampField(m:ℕ)(w:ℂ)(r:ℝ):Coeff:=
 two (w*coeffF m r) (w*coeffG m r) (w*coeffH m r)
def ampExterior(m:ℕ)(w dw:ℂ)(r:ℝ):Coeff:=
 three (dw*coeffG m r-w*(-I*(hpDer m r:ℂ)))
       (dw*coeffH m r+2*(w*coeffF m r))
       (w*(hpDer m r:ℂ)+2*(w*coeffG m r))

theorem arbitrary_amplitude_exterior(m:ℕ)(w:ℝ→ℂ)(dw:ℂ)(t r:ℝ)(D:HasDerivAt w dw t)
 (M:0<m)(A:0<r)(B:r<Real.pi/2)(j:Fin 10):
 extRow (w t*coeffF m r) (w t*coeffG m r) (w t*coeffH m r)
  (deriv (fun t=>w t*coeffF m r) t) (deriv (fun t=>w t*coeffG m r) t)
  (deriv (fun t=>w t*coeffH m r) t) (deriv (fun r=>w t*coeffF m r) r)
  (deriv (fun r=>w t*coeffG m r) r) (deriv (fun r=>w t*coeffH m r) r)
  (rowTriple j).1 (rowTriple j).2.1 (rowTriple j).2.2=
 ampExterior m (w t) dw r (rowSlot j):=by
 rw [true_exterior_rows]
 have G:deriv (fun t=>w t*coeffG m r) t=dw*coeffG m r:=(D.mul_const _).deriv
 have H:deriv (fun t=>w t*coeffH m r) t=dw*coeffH m r:=(D.mul_const _).deriv
 have F:deriv (fun r=>w t*coeffF m r) r=w t*(-I*(hpDer m r:ℂ)):=
   (((actual_radial_deriv m r M A B).ofReal_comp.const_mul (-I)).const_mul (w t)).deriv
 have R:deriv (fun r=>w t*coeffH m r) r=w t*(hpDer m r:ℂ):=
   ((actual_radial_deriv m r M A B).ofReal_comp.const_mul (w t)).deriv
 rw [G,H,F,R]
 rfl

theorem amplitude_residual(m:ℕ)(w dw:ℂ)(r:ℝ)(A:0<r)(B:r<Real.pi/2)(J:Slot):
 star (aScale r) (bScale r) (ampExterior m w dw r) J-I*(m:ℂ)*ampField m w r J=
 two 0 (-(dw-I*(frequency m:ℂ)*w)*coeffH m r/(bScale r:ℂ))
    (-(bScale r:ℂ)/(aScale r:ℂ)^2*(dw-I*(frequency m:ℂ)*w)*coeffG m r) J:=by
 have E:=global_physical_row m r A B J
 rw [actual_star _ _ (a_positive r A B) (b_positive r A B)] at E
 rw [ampExterior,actual_star _ _ (a_positive r A B) (b_positive r A B)]
 unfold ampField
 unfold two at E ⊢
 split_ifs at E ⊢ <;>linear_combination w*E

theorem exact_amplitude_flow(m:ℕ)(w dw:ℂ)(r:ℝ)(A:0<r)(B:r<Real.pi/2):
 (∀J:Slot,star (aScale r) (bScale r) (ampExterior m w dw r) J=I*(m:ℂ)*ampField m w r J)
  ↔dw=I*(frequency m:ℂ)*w:=by
 constructor
 · intro X
   have E:=amplitude_residual m w dw r A B rSlot
   rw [X,sub_self] at E
   have T:rSlot≠tSlot:=by decide
   simp only [two,T,ite_false,ite_true] at E
   have H:coeffH m r≠0:=by
     unfold coeffH
     have P:0<hp m r:=by unfold hp;positivity [cos_positive r A B,sin_positive r A B]
     exact_mod_cast P.ne'
   have Z:(bScale r:ℂ)≠0:=by exact_mod_cast (b_positive r A B).ne'
   have Q:-(dw-I*(frequency m:ℂ)*w)*coeffH m r=0:=by
     field_simp [Z] at E
     simpa only [zero_mul,neg_mul] using E.symm
   exact sub_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp Q).resolve_right H))
 · intro E J
   have Q:=amplitude_residual m w dw r A B J
   have Z:two 0 (-(dw-I*(frequency m:ℂ)*w)*coeffH m r/(bScale r:ℂ))
      (-(bScale r:ℂ)/(aScale r:ℂ)^2*(dw-I*(frequency m:ℂ)*w)*coeffG m r) J=0:=by
     rw [E,sub_self]
     simp [two]
   rw [Z] at Q
   exact sub_eq_zero.mp Q

#print axioms arbitrary_amplitude_exterior
#print axioms amplitude_residual
#print axioms exact_amplitude_flow
end AdS5CFT4.Protected.GlobalTwoForm
