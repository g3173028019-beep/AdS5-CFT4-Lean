import AdS5CFT4.Moduli.CoulombShearProbeDispersion
/-! Actual local directional derivatives of the inverse W fourth
mass on a noncoincident six-dimensional Cartan displacement.
These are derived independently from the measured mass, not via
assuming the dual harmonic function is already harmonic. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombShear
open StaticForce Real Finset Filter Set
open scoped BigOperators Topology

def movedD(d v:RealSix)(t:ℝ):RealSix:=fun I=>d I+t*v I
def shiftedSq(d v:RealSix)(t:ℝ):ℝ:=massSq (movedD d v t)
def shiftedDot(d v:RealSix)(t:ℝ):ℝ:=dot (movedD d v t) v

def invW(g:ℝ)(d v:RealSix)(t:ℝ):ℝ:=1/(g^4*(shiftedSq d v t)^2)
def invWD(g:ℝ)(d v:RealSix)(t:ℝ):ℝ:= -4*shiftedDot d v t/(g^4*(shiftedSq d v t)^3)
def invWDD(g:ℝ)(d v:RealSix)(t:ℝ):ℝ:=
 24*(shiftedDot d v t)^2/(g^4*(shiftedSq d v t)^4)-
 4*massSq v/(g^4*(shiftedSq d v t)^3)

theorem shifted_sq_jet(d v:RealSix)(t:ℝ):
 HasDerivAt (shiftedSq d v) (2*shiftedDot d v t) t:=by
 have J(I:Fin 6):HasDerivAt (fun s:ℝ=>(d I+s*v I)^2)
    (2*(d I+t*v I)*v I) t:=by
  have H:=(((hasDerivAt_id t).mul_const (v I)).const_add (d I)).pow 2
  convert H using 1
  · rfl
  · simp
 have H:=HasDerivAt.fun_sum (fun I (_:I∈Finset.univ)=>J I)
 convert H using 1
 · rfl
 · unfold shiftedDot dot movedD
   rw [mul_sum]
   apply sum_congr rfl
   intro I _
   ring

theorem shifted_dot_jet(d v:RealSix)(t:ℝ):
 HasDerivAt (shiftedDot d v) (massSq v) t:=by
 have J(I:Fin 6):HasDerivAt (fun s:ℝ=>(d I+s*v I)*v I) (v I^2) t:=by
  simpa [pow_two] using (((hasDerivAt_id t).mul_const (v I)).const_add (d I)).mul_const (v I)
 exact HasDerivAt.fun_sum (fun I (_:I∈Finset.univ)=>J I)

theorem invW_jet {g:ℝ}(gp:0<g)(d v:RealSix){t:ℝ}(P:0<shiftedSq d v t):
 HasDerivAt (invW g d v) (invWD g d v t) t:=by
 have J:=((hasDerivAt_const t (1:ℝ)).div (((shifted_sq_jet d v t).pow 2).const_mul (g^4))
   (mul_ne_zero (pow_ne_zero _ gp.ne') (pow_ne_zero _ P.ne')))
 apply J.congr_deriv
 unfold invWD
 norm_num
 field_simp [gp.ne',P.ne'] <;>ring

theorem invWD_jet {g:ℝ}(gp:0<g)(d v:RealSix){t:ℝ}(P:0<shiftedSq d v t):
 HasDerivAt (invWD g d v) (invWDD g d v t) t:=by
 have J:=(((shifted_dot_jet d v t).const_mul (-4)).div
  (((shifted_sq_jet d v t).pow 3).const_mul (g^4)) (mul_ne_zero (pow_ne_zero _ gp.ne') (pow_ne_zero _ P.ne')))
 apply J.congr_deriv
 unfold invWDD
 norm_num
 field_simp [gp.ne',P.ne'] <;>ring

lemma movedD_zero(d v:RealSix):movedD d v 0=d:=by funext I;simp [movedD]
lemma shiftedSq_zero(d v:RealSix):shiftedSq d v 0=massSq d:=by rw [shiftedSq,movedD_zero]
lemma shiftedDot_zero(d v:RealSix):shiftedDot d v 0=dot d v:=by rw [shiftedDot,movedD_zero]

theorem positive_shiftedSq {d:RealSix}(dn:d≠0)(v:RealSix):
 ∀ᶠ t in 𝓝 (0:ℝ),0<shiftedSq d v t:=by
 have D:0<shiftedSq d v 0:=by rw [shiftedSq_zero];exact mass_pos dn
 exact (shifted_sq_jet d v 0).continuousAt (Ioi_mem_nhds D)

theorem actual_invW_second {g:ℝ}(gp:0<g){d:RealSix}(dn:d≠0)(v:RealSix):
 HasDerivAt (deriv (invW g d v)) (invWDD g d v 0) 0:=by
 have H:0<shiftedSq d v 0:=by rw [shiftedSq_zero];exact mass_pos dn
 apply (invWD_jet gp d v H).congr_of_eventuallyEq
 filter_upwards [positive_shiftedSq dn v] with t ht
 exact (invW_jet gp d v ht).deriv

def scalarAxis(i:Fin 6):RealSix:=fun j=>if j=i then 1 else 0
theorem axis_mass(i:Fin 6):massSq (scalarAxis i)=1:=by
 simp [massSq,scalarAxis,apply_ite]
theorem axis_projection(d:RealSix)(i:Fin 6):dot d (scalarAxis i)=d i:=by
 simp [dot,scalarAxis,mul_ite]

theorem six_axis_harmonic (g:ℝ)(d:RealSix):
 (∑i:Fin 6,invWDD g d (scalarAxis i) 0)=0:=by
 have E(i:Fin 6):invWDD g d (scalarAxis i) 0=
    24*d i^2/(g^4*massSq d^4)-4/(g^4*massSq d^3):=by
  rw [invWDD,shiftedSq_zero,shiftedDot_zero,axis_projection,axis_mass,mul_one]
 simp_rw [E,sum_sub_distrib]
 rw [←sum_div,←mul_sum]
 change 24*massSq d/(g^4*massSq d^4)-(∑_:Fin 6,4/(g^4*massSq d^3))=0
 simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat]
 by_cases h:g=0
 · simp [h]
 · by_cases z:massSq d=0
   · simp [z]
   · field_simp [h,z] <;>ring

theorem radial_second_pos {g:ℝ}(gp:0<g){d:RealSix}(dn:d≠0):
 0 < invWDD g d d 0:=by
 have S:0<massSq d:=mass_pos dn
 unfold invWDD
 rw [shiftedDot_zero,shiftedSq_zero]
 have E:dot d d=massSq d:=by simp [dot,massSq,pow_two]
 rw [E]
 have H:24*massSq d^2/(g^4*massSq d^4)-4*massSq d/(g^4*massSq d^3)=
   20/(g^4*massSq d^2):=by field_simp [gp.ne',S.ne'];ring
 rw [H]
 positivity

theorem tangent_second_neg {g:ℝ}(gp:0<g){d v:RealSix}(dn:d≠0)(vn:v≠0)(orth:dot d v=0):
 invWDD g d v 0<0:=by
 have Sd:=mass_pos dn
 have Sv:=mass_pos vn
 unfold invWDD
 rw [shiftedDot_zero,shiftedSq_zero]
 simp only [orth,zero_pow (by decide:2≠0),mul_zero,zero_div,zero_sub]
 exact neg_neg_of_pos (by positivity)

#print axioms actual_invW_second
#print axioms six_axis_harmonic
#print axioms radial_second_pos
#print axioms tangent_second_neg
end AdS5CFT4.Moduli.CoulombShear
