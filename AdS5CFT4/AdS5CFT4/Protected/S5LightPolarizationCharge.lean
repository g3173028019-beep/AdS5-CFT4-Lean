import AdS5CFT4.Protected.S5LightPolarizationTransition
/-! The original finite-rank light SPO state with two null-polarized
R planes. Rotate the second actual plane, keeping the first fixed.
The genuine color-state overlap measures a finite binomial charge
characteristic, with quantum fluctuations controlled by p not N. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet.LightBerry
open MvPolynomial Finset RoundFive
open AdS5CFT4.Protected.SingleParticle (projectedSingle)
open AdS5CFT4.Protected.WickReal.Frame (pairing)
open Complex Real
open scoped Classical ComplexConjugate

def phase(t:ℝ):ℂ:= (Real.cos t:ℂ)+I*(Real.sin t:ℂ)
def rotation(t:ℝ)(s:Six):Six:=
 ![s 0,s 1,(Real.cos t:ℂ)*s 2+(Real.sin t:ℂ)*s 3,
  -(Real.sin t:ℂ)*s 2+(Real.cos t:ℂ)*s 3,s 4,s 5]

/-- The rotation is on the actual internal real 2-plane, not a
formal phase attached to an independent state label. -/
lemma actual_rotated_polarization(w:ℂ)(t:ℝ):
 rotation t (pol w)=pol (w*phase t):=by
 ext i
 fin_cases i <;> simp [rotation,pol,phase] <;>ring_nf <;>simp [Complex.I_sq]

def weight(w:ℂ):ℝ:=normSq w/(1+normSq w)
lemma weight_bounds(w:ℂ):0≤weight w∧weight w<1:=by
 have H:0<1+normSq w:=by linarith [normSq_nonneg w]
 exact ⟨div_nonneg (normSq_nonneg _) H.le,(div_lt_one H).2 (by linarith)⟩

def characteristic(N p:ℕ)(w:ℂ)(t:ℝ):ℂ:=
 Gaussian.inner (state N p w) (state N p (w*phase t))/
 Gaussian.inner (state N p w) (state N p w)

def chargeBase(q:ℝ)(t:ℝ):ℂ:=1-(q:ℂ)+(q:ℂ)*phase t

lemma actual_phase_pair(w:ℂ)(t:ℝ):
 pairing (pol w) (pol (w*phase t))=2*(1+(normSq w:ℂ)*phase t):=by
 rw [pair_chart]
 simp [pairing,AdS5CFT4.Localization.GiantOrientation.chart,Fin.sum_univ_succ]
 rw [←mul_assoc,mul_comm (conj w) w,Complex.mul_conj]

lemma actual_self_pair(w:ℂ):pairing (pol w) (pol w)=2*(1+(normSq w:ℂ)):=by
 have H:=actual_phase_pair w 0
 simpa [phase] using H

theorem actual_characteristic {N p:ℕ}(hN:p≤N)(hp:2≤p)(w:ℂ)(t:ℝ):
 characteristic N p w t=chargeBase (weight w) t^p:=by
 have C:Gaussian.inner (projectedSingle N p) (projectedSingle N p)≠0:=by
    intro E
    have H:=actual_monic_norm_pos hN hp;rw [E] at H;simp at H
 have A:(1:ℂ)+(normSq w:ℂ)≠0:=by exact_mod_cast (show (1:ℝ)+normSq w≠0 by linarith [normSq_nonneg w])
 unfold characteristic
 rw [light_Gram hN hp,light_Gram hN hp,actual_phase_pair,actual_self_pair,mul_pow,mul_pow]
 unfold chargeBase weight
 push_cast
 calc _=(((1:ℂ)+(normSq w:ℂ)*phase t)/(1+(normSq w:ℂ)))^p:=by
          rw [div_pow]
          field_simp [C,A,pow_ne_zero p (by norm_num:(2:ℂ)≠0)]
      _=_:=by
          congr 1
          field_simp [A]
          ring

/-- Finite nonnegative charge law for the normalized original scalar
overlap. The coefficient at angle frequency k is binomial. -/
def prob(p k:ℕ)(q:ℝ):ℝ:=(p.choose k:ℝ)*q^k*(1-q)^(p-k)
theorem prob_nonneg(p k:ℕ){q:ℝ}(h:0≤q)(h1:q≤1):0≤prob p k q:=by unfold prob;positivity
theorem finite_prob_sum(p:ℕ)(q:ℝ):∑k∈range (p+1),prob p k q=1:=by
 rw [←show (q+(1-q))^p=1 by ring_nf]
 rw [add_pow]
 apply sum_congr rfl;intro k hk
 unfold prob;ring

theorem actual_charge_distribution {N p:ℕ}(hN:p≤N)(hp:2≤p)(w:ℂ)(t:ℝ):
 characteristic N p w t=∑k∈range (p+1),(prob p k (weight w):ℂ)*phase t^k:=by
 rw [actual_characteristic hN hp]
 unfold chargeBase
 rw [add_comm,add_pow]
 apply sum_congr rfl;intro k hk
 unfold prob
 push_cast
 rw [mul_pow]
 ring

lemma phase_jet(t:ℝ):HasDerivAt phase (I*phase t) t:=by
 have A:HasDerivAt (fun t:ℝ=>(Real.cos t:ℂ)) (-((Real.sin t:ℝ):ℂ)) t:=by simpa using (Real.hasDerivAt_cos t).ofReal_comp
 have B:HasDerivAt (fun t:ℝ=>(Real.sin t:ℂ)) (Real.cos t:ℂ) t:=(Real.hasDerivAt_sin t).ofReal_comp
 unfold phase
 convert A.add (B.const_mul I) using 1
 ring_nf
 simp [Complex.I_sq]
 ring

lemma chargeBase_jet(q t:ℝ):HasDerivAt (chargeBase q) ((q:ℂ)*I*phase t) t:=by
 unfold chargeBase
 convert ((phase_jet t).const_mul (q:ℂ)).const_add (1-(q:ℂ)) using 1
 ring

lemma actual_characteristic_jet {N p:ℕ}(hN:p≤N)(hp:2≤p)(w:ℂ)(t:ℝ):
 HasDerivAt (characteristic N p w)
 ((p:ℂ)*chargeBase (weight w) t^(p-1)*(weight w:ℂ)*I*phase t) t:=by
 convert (chargeBase_jet (weight w) t).pow p using 1
 · funext s;exact actual_characteristic hN hp w s
 · ring

def mean(N p:ℕ)(w:ℂ):ℝ:=(deriv (characteristic N p w) 0).im
def variance(N p:ℕ)(w:ℂ):ℝ:= -(deriv (deriv (characteristic N p w)) 0).re-(mean N p w)^2

theorem actual_mean {N p:ℕ}(hN:p≤N)(hp:2≤p)(w:ℂ):
 mean N p w=(p:ℝ)*weight w:=by
 unfold mean
 rw [(actual_characteristic_jet hN hp w 0).deriv]
 simp [chargeBase,phase,Complex.mul_im]

theorem actual_second_jet {N p:ℕ}(hN:p≤N)(hp:2≤p)(w:ℂ):
 HasDerivAt (deriv (characteristic N p w))
  (-((p:ℂ)*(weight w:ℂ))-((p:ℂ)*((p:ℂ)-1))*(weight w:ℂ)^2) 0:=by
 have H:=((chargeBase_jet (weight w) 0).pow (p-1)).mul (phase_jet 0)
 have C:=H.const_mul ((p:ℂ)*(weight w:ℂ)*I)
 convert C using 1
 · funext t
   rw [(actual_characteristic_jet hN hp w t).deriv]
   simp only [Pi.mul_apply,Pi.pow_apply]
   ring
 · simp only [Pi.pow_apply]
   rw [show chargeBase (weight w) 0=1 by simp [chargeBase,phase],
       show phase 0=1 by simp [phase],Nat.cast_sub (by omega:1≤p)]
   simp only [one_pow,mul_one,one_mul, Nat.cast_one]
   ring_nf
   simp [Complex.I_sq]
   ring

/-- True second cumulant of the selected internal charge. The
relative fluctuation is governed by the charge p, not by a planar
color or classical-brane approximation. -/
theorem actual_variance {N p:ℕ}(hN:p≤N)(hp:2≤p)(w:ℂ):
 variance N p w=(p:ℝ)*weight w*(1-weight w):=by
 unfold variance
 rw [(actual_second_jet hN hp w).deriv,actual_mean hN hp]
 simp [pow_two,Complex.mul_re,Complex.mul_im]
 ring

#print axioms actual_rotated_polarization
#print axioms actual_characteristic
#print axioms actual_charge_distribution
#print axioms actual_mean
#print axioms actual_variance
end AdS5CFT4.Protected.S5Packet.LightBerry
