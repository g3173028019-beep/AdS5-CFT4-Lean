import AdS5CFT4.SUSY.MarginalSpinWave
/-! Actual direct Euclidean DO block multiplied by sin θ has
the measured sine series with frequency ℓ+1+i−j. This closes
the source binding before angular integration; θ endpoints
are measure zero and kept out of division by sin θ. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real Complex Filter Blocks
open scoped Topology ComplexConjugate

lemma circle_product(r θ:ℝ):circle r θ*circle r (-θ)=(r^2:ℝ):=by
 unfold circle
 calc _=(r:ℂ)^2*(cis θ*cis (-θ)):=by ring
      _=_:=by rw [←cis_add,add_neg_cancel];simp [cis]
lemma circle_difference(r θ:ℝ):circle r θ-circle r (-θ)=((2*r*Real.sin θ:ℝ):ℂ)*Complex.I:=by
 unfold circle cis
 rw [Complex.exp_mul_I,Complex.exp_mul_I]
 push_cast
 simp only [Complex.cos_neg,Complex.sin_neg,←Complex.ofReal_sin]
 ring
lemma pref_sin_cancel{r θ:ℝ}(hr:0<r)(hθ:0<θ∧θ<π):
 (Real.sin θ:ℂ)*pref (circle r θ) (circle r (-θ))*(2*Complex.I)=(r:ℂ):=by
 have D:0<Real.sin θ:=sin_pos_of_pos_of_lt_pi hθ.1 hθ.2
 unfold pref
 rw [circle_product,circle_difference]
 push_cast
 have S:Complex.sin (θ:ℂ)≠0:=by rw [←Complex.ofReal_sin];exact Complex.ofReal_ne_zero.mpr D.ne'
 field_simp [(Complex.ofReal_ne_zero.mpr hr.ne'),S,Complex.I_ne_zero] <;>ring
lemma sub_conj_im(z:ℂ):z-conj z=2*(z.im:ℂ)*Complex.I:=by
 apply Complex.ext <;>simp [Complex.mul_re,Complex.mul_im] <;>ring
lemma pairSum_conj(d:Packet)(r θ:ℝ):
 (∑'p:ℕ×ℕ,pairWave d r (-θ) p)=conj (∑'p:ℕ×ℕ,pairWave d r θ p):=by
 change _=star (∑'p:ℕ×ℕ,pairWave d r θ p)
 rw [tsum_star]
 exact tsum_congr (fun p=>(pairWave_conj d r θ p).symm)
lemma pairSum_im(d:Packet){r:ℝ}(hr:0≤r)(hr1:r<1)(θ:ℝ):
 (∑'p:ℕ×ℕ,pairWave d r θ p).im=∑'p:ℕ×ℕ,pairSin d r θ p:=by
 have H:=Complex.imCLM.hasSum ((pairWave_summable d hr hr1 θ).of_norm.hasSum)
 have J:=H.congr_fun (fun p=>(pairWave_im d r θ p).symm)
 exact J.tsum_eq.symm
lemma high_read(d:Packet):high d.dim d.spin=(h d:ℂ):=by
 unfold high h
 push_cast;ring
lemma low_read(d:Packet):low d.dim d.spin=(g d:ℂ):=by
 unfold low g
 push_cast;ring

def physicalDO(d:Packet)(r θ:ℝ):ℂ:=
 dolanOsborn (shiftParam d) (shiftParam d) d.dim d.spin (circle r θ) (circle r (-θ))

theorem actual_DO_sine_read(d:Packet){r θ:ℝ}(hr:0<r)(hr1:r<1)(hθ:0<θ∧θ<π):
 (Real.sin θ:ℂ)*physicalDO d r θ=((r^d.dim*(∑'p:ℕ×ℕ,pairSin d r θ p):ℝ):ℂ):=by
 let W:=∑'p:ℕ×ℕ,pairWave d r θ p
 have A:=actual_pair_seed_product d hr hr1 ⟨by linarith [Real.pi_pos,hθ.1],hθ.2⟩
 have B:=actual_pair_seed_product d hr hr1 (θ:= -θ) ⟨by linarith [hθ.2],by linarith [Real.pi_pos,hθ.1]⟩
 rw [neg_neg,pairSum_conj] at B
 unfold physicalDO dolanOsborn block alternating
 rw [high_read,low_read,A,mul_comm (seed (shiftParam d) (shiftParam d) (g d) (circle r θ)),
      B,←mul_sub]
 change _* (pref _ _ * ((r^(d.dim-1):ℝ)*(W-conj W)))=_
 rw [sub_conj_im]
 calc
      _=(r^(d.dim-1):ℝ)*(W.im:ℂ)*((Real.sin θ:ℂ)*pref (circle r θ) (circle r (-θ))*(2*Complex.I)):=by ring
      _=(r^(d.dim-1):ℝ)*(W.im:ℂ)*(r:ℂ):=by rw [pref_sin_cancel hr hθ]
      _=_:=by
        unfold W
        rw [pairSum_im d hr.le hr1]
        push_cast
        have K:r^(d.dim-1)*r=r^d.dim:=by rw [←Real.rpow_add_one hr.ne',sub_add_cancel]
        norm_cast
        rw [mul_right_comm,K]
theorem actual_DO_sine_real(d:Packet){r θ:ℝ}(hr:0<r)(hr1:r<1)(hθ:0<θ∧θ<π):
 (physicalDO d r θ).re*Real.sin θ=r^d.dim*(∑'p:ℕ×ℕ,pairSin d r θ p):=by
 have H:=congrArg Complex.re (actual_DO_sine_read d hr hr1 hθ)
 simp [Complex.mul_re,←Complex.ofReal_sin] at H
 linarith only [H]

#print axioms actual_DO_sine_read
#print axioms actual_DO_sine_real
end AdS5CFT4.SUSY.MarginalSpin
