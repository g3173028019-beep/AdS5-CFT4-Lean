import AdS5CFT4.SUSY.MarginalSpinMeasured
/-! The dimension-two external wall persists at EVERY exchanged
long symmetric-traceless spin. A literal positive polynomial
controls the ratio, and any nonzero source weight gives harmonic
divergence of the bare inverse-gap sum in that single family. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real MarginalDescendant

def wallN(d:Packet)(x:ℝ):ℝ:=(1+h d*x)^2*(1+(h d-1)*x)^2
def wallD(d:Packet)(x:ℝ):ℝ:=(1+(2*h d-1)*x)*(1+((d.spin:ℝ)+1)*x)*(1+(d.dim-2)*x)
def twistGap(d:Packet):ℝ:=d.dim-d.spin-2
def wallK(d:Packet):ℝ:=2*(d.spin:ℝ)^2+2*(d.spin:ℝ)*twistGap d+2*d.spin+(twistGap d)^2
theorem actual_wall_spin_difference(d:Packet)(x:ℝ):
 wallN d x-wallD d x=x^2*(wallK d/2*(1+(2*(d.spin:ℝ)+twistGap d+1)*x)+
  ((2*(d.spin:ℝ)+twistGap d)^2*(2*(d.spin:ℝ)+twistGap d+2)^2/16)*x^2):=by
 unfold wallN wallD wallK twistGap h
 ring
lemma spinWallRatio_ge(d:Packet)(E:d.external=2){x:ℝ}(hx:0≤x):1≤spinRatioFun d 0 x:=by
 have G:0<twistGap d:=by unfold twistGap;linarith [d.unitarity]
 have H:0<2*h d-1:=by unfold h;linarith [dim_gap d,Nat.cast_nonneg (α:=ℝ) d.spin]
 have D:0<wallD d x:=by unfold wallD;positivity [dim_gap d]
 have K:0≤wallK d:=by unfold wallK;positivity
 have P:0≤x^2*(wallK d/2*(1+(2*(d.spin:ℝ)+twistGap d+1)*x)+
     ((2*(d.spin:ℝ)+twistGap d)^2*(2*(d.spin:ℝ)+twistGap d+2)^2/16)*x^2):=by positivity
 have J:wallD d x≤wallN d x:=by linarith [actual_wall_spin_difference d x]
 have S:shiftParam d=1:=by unfold shiftParam;rw [E];norm_num
 unfold spinRatioFun
 rw [S,add_sub_cancel_right,show h d+1-2=h d-1 by ring,pow_zero,one_mul]
 change 1≤wallN d x/wallD d x
 exact (le_div_iff₀ D).2 (by simpa using J)
lemma wallScalarCoeff_ground_pos(d:Packet)(E:d.external=2):0<scalarCoeff d 0:=by
 rw [actual_scalar_coeff_ground]
 unfold B coeff
 have S:shiftParam d=1:=by unfold shiftParam;rw [E];norm_num
 rw [S]
 positivity [rise_pos (show 0<g d+1 by positivity [g_pos d]) d.spin,
   rise_pos (show 0<2*g d by positivity [g_pos d]) d.spin]
theorem wallScalarCoeff_lower(d:Packet)(E:d.external=2)(n:ℕ):scalarCoeff d 0≤scalarCoeff d n:=by
 induction n with
 | zero=>rfl
 | succ n ih=>
   have H:=actual_spinScaled_step d 0 n
   simp only [spinScaled,pow_zero,div_one] at H
   rw [H]
   have R:=spinWallRatio_ge d E (show 0≤((n:ℝ)+1)⁻¹ by positivity)
   calc
      _≤scalarCoeff d n:=ih
      _=1*scalarCoeff d n:=by ring
      _≤_:=mul_le_mul_of_nonneg_right R (scalarCoeff_nonneg d n)

theorem actual_spinWall_moment_diverges(d:Packet)(E:d.external=2):
 ¬Summable (spinMoment d 1):=by
 intro S
 let K:=d.dim+(d.spin:ℝ)+2
 let Q:=scalarCoeff d 0
 have HK:0<K:=by unfold K;linarith [dim_gap d,Nat.cast_nonneg (α:=ℝ) d.spin]
 have HQ:0<Q:=wallScalarCoeff_ground_pos d E
 have A:∀n:ℕ,Q/(K*((n:ℝ)+1))≤spinMoment d 1 (n+1):=by
    intro n
    have G:0<spinGap d (n+1):=by unfold spinGap;rw [E];push_cast;linarith [dim_gap d,Nat.cast_nonneg (α:=ℝ) d.spin,Nat.cast_nonneg (α:=ℝ) n]
    have H:spinGap d (n+1)≤K*((n:ℝ)+1):=by
      unfold spinGap K;rw [E];push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0<d.dim+d.spin by
           linarith [dim_gap d,Nat.cast_nonneg (α:=ℝ) d.spin]).le]
    unfold spinMoment
    rw [pow_one,abs_of_pos G]
    calc
      _≤Q/spinGap d (n+1):=div_le_div_of_nonneg_left HQ.le G H
      _≤_:=div_le_div_of_nonneg_right (wallScalarCoeff_lower d E _) G.le
 have M:=Summable.of_nonneg_of_le
   (fun n:ℕ=>div_nonneg HQ.le (mul_nonneg HK.le (by positivity:0≤(n:ℝ)+1))) A ((summable_nat_add_iff 1).2 S)
 have B:=M.mul_left (K/Q)
 have T:Summable (fun n:ℕ=>(1:ℝ)/((n:ℝ)+1)):=by
   convert B using 1
   funext n
   field_simp [HK.ne',HQ.ne']
 apply Real.not_summable_one_div_natCast
 apply (summable_nat_add_iff 1).1
 simpa only [Nat.cast_add,Nat.cast_one] using T

theorem actual_spinWall_measured_diverges(d:Packet)(E:d.external=2){C2:ℝ}(HC:0<C2):
 ¬Summable (measuredMoment d C2 1):=by
 intro H
 have B:measuredMoment d C2 1=(fun n=>4*π^4*C2*spinMoment d 1 n):=by
   funext n;unfold measuredMoment measuredLevel spinMoment;ring
 rw [B] at H
 have C:0<4*π^4*C2:=by positivity
 have K:=H.mul_left ((4*π^4*C2)⁻¹)
 have F:(fun n=>(4*π^4*C2)⁻¹*(4*π^4*C2*spinMoment d 1 n))=spinMoment d 1:=by
    funext n;field_simp [C.ne',Real.pi_ne_zero,HC.ne']
 rw [F] at K
 exact actual_spinWall_moment_diverges d E K
#print axioms actual_wall_spin_difference
#print axioms actual_spinWall_measured_diverges
end AdS5CFT4.SUSY.MarginalSpin
