import AdS5CFT4.Perturbative.NearBMNFiniteBoxLegendre

/-! The actual light-cone length J_+=J+aH is energy dependent.
For fixed λ'=λ/J² the momentum of either nonzero mode is
p0/(1+aH/J). The previously measured finite-circle interaction
is used, not the infinite-line S matrix. The conclusion is an
asymptotic on a selected perturbatively closed branch, conditional
on the stated o(1/J) remainder control (not a theorem of the
complete interacting Green-Schwarz string). -/
noncomputable section
namespace AdS5CFT4.Perturbative.NearBMN.FiniteBox
open Filter Topology

def lengthRatio(a ε H:ℝ):ℝ:=1+a*ε*H
def movingMomentum(a p ε H:ℝ):ℝ:=p/lengthRatio a ε H
def movingInteraction(a p ε H:ℝ):ℝ:=
  -2*(1-2*a)*ε*(movingMomentum a p ε H)^2/lengthRatio a ε H

theorem momentum_square_difference(a p ε H:ℝ)(he:ε≠0)
    (hd:lengthRatio a ε H≠0):
    ((movingMomentum a p ε H)^2-p^2)/ε=
      -p^2*a*H*(2+a*ε*H)/(lengthRatio a ε H)^2:=by
  unfold movingMomentum
  field_simp [he,hd]
  unfold lengthRatio
  ring

theorem energy_difference(p q:ℝ):
    boxOmega p-boxOmega q=(p^2-q^2)/(boxOmega p+boxOmega q):=by
  have h:boxOmega p+boxOmega q≠0:=ne_of_gt (add_pos (boxOmega_pos p) (boxOmega_pos q))
  field_simp [h]
  nlinarith [boxOmega_sq p,boxOmega_sq q]

theorem length_limit {ι:Type*}{F:Filter ι}(a H0:ℝ)(ε H:ι→ℝ)
    (he:Tendsto ε F (𝓝 0))(hh:Tendsto H F (𝓝 H0)):
    Tendsto (fun t=>lengthRatio a (ε t) (H t)) F (𝓝 1):=by
  simpa [lengthRatio] using ((he.const_mul a).mul hh).const_add 1

theorem momentum_limit {ι:Type*}{F:Filter ι}(a p H0:ℝ)(ε H:ι→ℝ)
    (he:Tendsto ε F (𝓝 0))(hh:Tendsto H F (𝓝 H0)):
    Tendsto (fun t=>movingMomentum a p (ε t) (H t)) F (𝓝 p):=by
  have Q: Tendsto (fun _:ι=>p) F (𝓝 p):=tendsto_const_nhds
  convert Q.div (length_limit a H0 ε H he hh) one_ne_zero using 1
  · funext t; rfl
  · simp

theorem omega_continuous:Continuous boxOmega:=by
  unfold boxOmega
  fun_prop

theorem free_length_feedback {ι:Type*}{F:Filter ι}(a p:ℝ)(ε H:ι→ℝ)
    (he:Tendsto ε F (𝓝 0))(hen:∀ᶠ t in F, ε t≠0)
    (hh:Tendsto H F (𝓝 (2*boxOmega p))):
    Tendsto (fun t=>2*(boxOmega (movingMomentum a p (ε t) (H t))-boxOmega p)/ε t)
      F (𝓝 (-4*a*p^2)):=by
  have D:=length_limit a (2*boxOmega p) ε H he hh
  have P:=momentum_limit a p (2*boxOmega p) ε H he hh
  have W:Tendsto (fun t=>boxOmega (movingMomentum a p (ε t) (H t))) F (𝓝 (boxOmega p)):=
    omega_continuous.continuousAt.tendsto.comp P
  have M:Tendsto (fun t=>2+a*ε t*H t) F (𝓝 2):=by
    simpa using ((he.const_mul a).mul hh).const_add 2
  have Q:Tendsto (fun t=> -p^2*a*H t*(2+a*ε t*H t)/(lengthRatio a (ε t) (H t))^2)
      F (𝓝 (-p^2*a*(2*boxOmega p)*2)):=by
    convert (((hh.const_mul (-p^2*a)).mul M).div (D.pow 2) (by norm_num)) using 1
    simp
  have Cst:Tendsto (fun _:ι=>boxOmega p) F (𝓝 (boxOmega p)):=tendsto_const_nhds
  have S:= (W.add Cst)
  have E:boxOmega p+boxOmega p≠0:=ne_of_gt (add_pos (boxOmega_pos p) (boxOmega_pos p))
  have A:= (Q.div S E).const_mul 2
  have C:2*((-p^2*a*(2*boxOmega p)*2)/(boxOmega p+boxOmega p)) = -4*a*p^2:=by
    field_simp [E,(boxOmega_pos p).ne'] <;>ring
  rw [C] at A
  apply A.congr'
  filter_upwards [hen,D.eventually_ne one_ne_zero] with t ht hd
  simp only [Pi.div_apply]
  rw [←momentum_square_difference a p (ε t) (H t) ht hd,energy_difference]
  ring

theorem quartic_limit {ι:Type*}{F:Filter ι}(a p H0:ℝ)(ε H:ι→ℝ)
    (he:Tendsto ε F (𝓝 0))(hen:∀ᶠ t in F,ε t≠0)
    (hh:Tendsto H F (𝓝 H0)):
    Tendsto (fun t=>movingInteraction a p (ε t) (H t)/ε t) F
      (𝓝 (-2*(1-2*a)*p^2)):=by
  have D:=length_limit a H0 ε H he hh
  have P:=momentum_limit a p H0 ε H he hh
  have A:Tendsto (fun t=> -2*(1-2*a)*(movingMomentum a p (ε t) (H t))^2/
      lengthRatio a (ε t) (H t)) F (𝓝 (-2*(1-2*a)*p^2)):=by
    convert (((P.pow 2).const_mul (-2*(1-2*a))).div D one_ne_zero) using 1
    simp
  apply A.congr'
  filter_upwards [hen,D.eventually_ne one_ne_zero] with t ht hd
  unfold movingInteraction
  field_simp [ht,hd] <;> ring

/-- Combined free length feedback and independently measured quartet:
the gauge-parameter dependence cancels, with physical
δ(E−J)=−2 λ' n²/J+o(1/J). -/
theorem physical_selected_energy_shift {ι:Type*}{F:Filter ι}
    (a p:ℝ)(ε H r:ι→ℝ)(he:Tendsto ε F (𝓝 0))
    (hen:∀ᶠ t in F,ε t≠0)(hh:Tendsto H F (𝓝 (2*boxOmega p)))
    (hr:Tendsto (fun t=>r t/ε t) F (𝓝 0))
    (hEq:∀ᶠ t in F,H t=2*boxOmega (movingMomentum a p (ε t) (H t))+
      movingInteraction a p (ε t) (H t)+r t):
    Tendsto (fun t=>(H t-2*boxOmega p)/ε t) F (𝓝 (-2*p^2)):=by
  have A:=(free_length_feedback a p ε H he hen hh).add
    (quartic_limit a p (2*boxOmega p) ε H he hen hh)
  have B:=A.add hr
  have C:(-4*a*p^2)+(-2*(1-2*a)*p^2)+0= -2*p^2:=by ring
  rw [C] at B
  apply B.congr'
  filter_upwards [hEq] with t ht
  calc
    _ = (2*boxOmega (movingMomentum a p (ε t) (H t))+movingInteraction a p (ε t) (H t)+r t-2*boxOmega p)/ε t := by ring
    _ = _ := by rw [←ht]

#print axioms momentum_square_difference
#print axioms free_length_feedback
#print axioms quartic_limit
#print axioms physical_selected_energy_shift
end AdS5CFT4.Perturbative.NearBMN.FiniteBox
