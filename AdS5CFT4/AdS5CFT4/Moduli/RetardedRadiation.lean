import AdS5CFT4.Moduli.RetardedStringCurrent
/-! Exact renormalized four-momentum flow of the retarded Lorentzian
solution. At any positive radial cutoff subtract the proper-time
derivative of the near-quark inertial momentum, not an arbitrary finite
counterterm. The resulting energy per unit *boundary coordinate time*
is positive and independent of cutoff. -/
noncomputable section
namespace AdS5CFT4.Moduli.RetardedString
open Matrix Finset
open scoped BigOperators
def sp(U W:V):ℝ:=∑j:Fin 3,U j.succ*W j.succ
theorem split_mink(U W:V):minkowski4 U W=-(U 0*W 0)+sp U W:=by
  simp [minkowski4,Fin.sum_univ_succ,sp]
theorem sp_nonneg(U:V):0≤sp U U:=sum_nonneg fun _ _↦mul_self_nonneg _
theorem schwarz(U W:V):sp U W^2≤sp U U*sp W W:=by
  simpa only [sp,sq] using sum_mul_sq_le_sq_mul_sq univ (fun j:Fin 3↦U j.succ) (fun j:Fin 3↦W j.succ)
theorem proper_bound(X:Trajectory)(s:ℝ):
    sp (X.a s) (X.a s)≤(X.u s 0)^2*acc2 X s:=by
  have en:=X.proper s;rw [split_mink] at en
  have ort:=orthogonal X s;rw [split_mink] at ort
  have cs:=schwarz (X.u s) (X.a s)
  rw [show sp (X.u s) (X.a s)=X.u s 0*X.a s 0 by linarith,
    show sp (X.u s) (X.u s)=(X.u s 0)^2-1 by nlinarith] at cs
  rw [acc2,split_mink];nlinarith only [cs]
theorem positive_accel(X:Trajectory)(s:ℝ):0≤acc2 X s:=by
  have h:0≤(X.u s 0)^2*acc2 X s:=(sp_nonneg _).trans (proper_bound X s)
  exact nonneg_of_mul_nonneg_right h (sq_pos_of_pos (X.future s))
def outward(T L:ℝ)(X:Trajectory)(s z:ℝ)(μ:Fin 4):ℝ:= -T*horizontal L X s z 1 μ
def endpoint(T L:ℝ)(X:Trajectory)(s z:ℝ)(μ:Fin 4):ℝ:=T*L^2/z*X.u s μ
def radiation(T L:ℝ)(X:Trajectory)(s z:ℝ)(μ:Fin 4):ℝ:=
  outward T L X s z μ-deriv (fun t↦endpoint T L X t z μ) s
def labPower(T L:ℝ)(X:Trajectory)(s z:ℝ):ℝ:=radiation T L X s z 0/X.u s 0
theorem near_derivative(T L:ℝ)(X:Trajectory)(s z:ℝ)(μ:Fin 4):
    HasDerivAt (fun t↦endpoint T L X t z μ) (T*L^2/z*X.a s μ) s:=(X.du s μ).const_mul _
theorem emitted_four(T:ℝ){L z:ℝ}(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ)(μ:Fin 4):
    radiation T L X s z μ=T*L^2*acc2 X s*X.u s μ:=by
  rw [radiation,outward,(near_derivative T L X s z μ).deriv,(horizontal_rows hL hz X s μ).2];ring
theorem lienard(T:ℝ){L z:ℝ}(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ):
    labPower T L X s z=T*L^2*acc2 X s:=by rw [labPower,emitted_four T hL hz];field_simp [(X.future s).ne']
theorem power_nonnegative{T L z:ℝ}(hT:0≤T)(hL:0<L)(hz:0<z)(X:Trajectory)(s:ℝ):
    0≤labPower T L X s z:=by rw [lienard _ hL hz];exact mul_nonneg (mul_nonneg hT (sq_nonneg _)) (positive_accel _ _)
theorem string_coefficient {gs α L r:ℝ}{N:ℕ}(hg:0<gs)(hr:0<r)(hα:0<α)(hL:0<L)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N):
    stringTension α*L^2=Real.sqrt (4*Real.pi*gs*N)/(2*Real.pi):=by
  have R:=(quantized_flux_iff_charge hg hr 1 (L^4) N).mp flux
  have e:Real.sqrt (4*Real.pi*gs*N)=L^2/α:=by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr;field_simp;linear_combination -R
  rw [e,stringTension,stringScale];ring
theorem D3_radiated_power {gs α L r z:ℝ}{N:ℕ}(hg:0<gs)(hr:0<r)(hα:0<α)(hL:0<L)(hz:0<z)
    (flux:magneticFiveFlux gs 1 (L^4) r=(2*Real.pi)^4*α^2*N)(X:Trajectory)(s:ℝ):
    labPower (stringTension α) L X s z=(Real.sqrt (4*Real.pi*gs*N)/(2*Real.pi))*acc2 X s:=by
  rw [lienard _ hL hz,string_coefficient hg hr hα hL flux]
#print axioms positive_accel
#print axioms emitted_four
#print axioms D3_radiated_power
end AdS5CFT4.Moduli.RetardedString
