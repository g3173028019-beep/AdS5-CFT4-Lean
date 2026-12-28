import AdS5CFT4.Localization.SchurGasTheta
/-! # Genuine ordered small-nome Schur coefficients
Independent gas/holonomy test of the protected finite-rank sector.
The true convergent spectral and theta series and their quantitative
tails give U(1):1+2q+q²+o(q²), U(2):1+2q+4q²+o(q²).
After the supplied physical decoupling of the central U(1),
SU(2) has 1+3q²+o(q²), with the protected triplet coefficient.
No complete interacting QFT or all-Schur-VOA theorem is inferred.
-/
noncomputable section
open Filter Set
open scoped Topology
namespace AdS5CFT4.Localization.SchurGas
def Qjet(f:ℝ→ℝ)(b q:ℝ):ℝ:=(f q-(1+b*q))/q^2
private theorem qToZero:Tendsto (fun q:ℝ↦q) (𝓝[>] (0:ℝ)) (𝓝 0):=
  tendsto_id.mono_left nhdsWithin_le_nhds
theorem normalized_error{f g:ℝ→ℝ}{C:ℝ}(E:∀q:ℝ,0<q→q≤1/2→|f q-g q|≤C*q^3):
    Tendsto (fun q↦(f q-g q)/q^2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  have T:Tendsto (fun q:ℝ↦C*q) (𝓝[>] (0:ℝ)) (𝓝 0):=by simpa using qToZero.const_mul C
  apply squeeze_zero_norm' _ T
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num)).filter_mono nhdsWithin_le_nhds] with q Q H
  have Q0:0<q:=Q
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (sq_pos_of_pos Q0),div_le_iff₀ (sq_pos_of_pos Q0)]
  calc _≤C*q^3:=E q Q0 H.le
       _=_:=by ring

theorem jet_from_error{f:ℝ→ℝ}{b c C:ℝ}
    (E:∀q:ℝ,0<q→q≤1/2→|f q-(1+b*q+c*q^2)|≤C*q^3):
    Tendsto (Qjet f b) (𝓝[>] (0:ℝ)) (𝓝 c):=by
  have H:=normalized_error E
  have J:Tendsto (fun q↦c+(f q-(1+b*q+c*q^2))/q^2) (𝓝[>] (0:ℝ)) (𝓝 c):=by simpa using H.const_add c
  apply J.congr'
  filter_upwards [self_mem_nhdsWithin] with q Q
  have Q0:0<q:=Q
  unfold Qjet
  field_simp [Q0.ne']
  ring
theorem base_from_jet{f:ℝ→ℝ}{b c:ℝ}
    (T:Tendsto (Qjet f b) (𝓝[>] (0:ℝ)) (𝓝 c)):
    Tendsto f (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have H:Tendsto (fun q↦1+b*q+Qjet f b q*q^2) (𝓝[>] (0:ℝ)) (𝓝 1):=by
    simpa using (((qToZero.const_mul b).const_add 1).add (T.mul (qToZero.pow 2)))
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with q Q
  have Q0:0<q:=Q
  unfold Qjet
  field_simp [Q0.ne']
  ring

theorem S1_jet:Tendsto (Qjet S1 0) (𝓝[>] (0:ℝ)) (𝓝 2):=by
  apply jet_from_error (C:=5)
  intro q Q Qh;simpa using S1_error Q Qh
theorem S2_jet:Tendsto (Qjet S2 (-2)) (𝓝[>] (0:ℝ)) (𝓝 4):=by
  apply jet_from_error (C:=11)
  intro q Q Qh
  have H:=S2_error Q Qh
  convert H using 2 <;>ring
theorem theta2_jet:Tendsto (Qjet theta2R 0) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  apply jet_from_error (C:=2)
  intro q Q Qh;simpa using theta2_error Q Qh
theorem theta3_jet:Tendsto (Qjet theta3R 2) (𝓝[>] (0:ℝ)) (𝓝 0):=by
  apply jet_from_error (C:=4)
  intro q Q Qh;simpa using theta3_error Q Qh

theorem UTwo_jet:Tendsto (Qjet Utwo 2) (𝓝[>] (0:ℝ)) (𝓝 4):=by
  have S:=base_from_jet S1_jet
  have H:Tendsto (fun q↦2*Qjet S1 0 q*(S1 q+1)-Qjet S2 (-2) q)
      (𝓝[>] (0:ℝ)) (𝓝 4):=by
    convert ((S1_jet.const_mul 2).mul (S.add_const 1)).sub S2_jet using 1 <;>norm_num
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin] with q Q
  have Q0:0<q:=Q
  unfold Qjet Utwo
  field_simp [Q0.ne'];ring
theorem UOne_jet:Tendsto (Qjet Uone 2) (𝓝[>] (0:ℝ)) (𝓝 1):=by
  have A:=base_from_jet theta3_jet
  have B:=base_from_jet theta2_jet
  have L:(Tendsto (fun q:ℝ↦1+2*q) (𝓝[>] 0) (𝓝 1)):=by
    simpa using (qToZero.const_mul 2).const_add 1
  have H:Tendsto (fun q↦(Qjet S1 0 q*theta3R q+Qjet theta3R 2 q-Qjet theta2R 0 q*(1+2*q))/theta2R q)
       (𝓝[>] (0:ℝ)) (𝓝 1):=by
    convert (((S1_jet.mul A).add theta3_jet).sub (theta2_jet.mul L)).div B one_ne_zero using 1 <;>norm_num
  apply H.congr'
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds] with q Q Q1
  have Q0:0<q:=Q
  have B0:theta2R q≠0:=(theta2_pos Q0 Q1).ne'
  unfold Qjet Uone
  field_simp [Q0.ne',B0];ring

theorem SU2_small:Tendsto (fun q↦(SUtwo q-1)/q^2) (𝓝[>] (0:ℝ)) (𝓝 3):=by
  have A:=base_from_jet UOne_jet
  have H:Tendsto (fun q↦(Qjet Utwo 2 q-Qjet Uone 2 q)/Uone q) (𝓝[>] (0:ℝ)) (𝓝 3):=by
    convert (UTwo_jet.sub UOne_jet).div A one_ne_zero using 1 <;>norm_num
  apply H.congr'
  have PE:∀ᶠq in 𝓝[>] (0:ℝ),0<Uone q:=A.eventually (Ioi_mem_nhds (show (0:ℝ)<1 by norm_num))
  filter_upwards [self_mem_nhdsWithin,PE] with q Q P
  have Q0:0<q:=Q
  unfold SUtwo Qjet
  field_simp [Q0.ne',P.ne'];ring
#print axioms UTwo_jet
#print axioms UOne_jet
#print axioms SU2_small
end AdS5CFT4.Localization.SchurGas
