import AdS5CFT4.SUSY.MarginalSpinWave
import AdS5CFT4.Protected.GlobalCylinderAngularNorm
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! Actual S³ zero-spin angular projection of each signed
integer frequency of the two-seed DO product. Both frequencies
+1 and −1 are retained, with opposite signs; higher harmonics
integrate to zero under the literal spherical measure. -/
noncomputable section
namespace AdS5CFT4.SUSY.MarginalSpin
open Real MeasureTheory Filter Set
open AdS5CFT4.Protected.GlobalCylinder
open scoped Interval Classical

abbrev angularMeasure:Measure ℝ:=volume.restrict (Ioo 0 π)
def signedPick(d:Packet)(p:ℕ×ℕ):ℝ:=
 if p.2=p.1+d.spin then 1 else if p.2=p.1+d.spin+2 then -1 else 0
lemma freq_int_cast(d:Packet)(p:ℕ×ℕ):
 freq d p=((d.spin:ℤ)+1+p.1-p.2:ℤ):=by unfold freq;push_cast;rfl
lemma signedPick_int_read(d:Packet)(p:ℕ×ℕ):
 signedPick d p=(if (d.spin:ℤ)+1+p.1-p.2=1 then 1 else
    if (d.spin:ℤ)+1+p.1-p.2= -1 then -1 else 0):=by
 unfold signedPick
 have A:p.2=p.1+d.spin↔(d.spin:ℤ)+1+p.1-p.2=1:=by omega
 have B:p.2=p.1+d.spin+2↔(d.spin:ℤ)+1+p.1-p.2= -1:=by omega
 simp only [A,B]
lemma actual_sine_integer(k:ℤ):
 (2/π)*(∫θ in (0:ℝ)..π,Real.sin θ*Real.sin ((k:ℝ)*θ))=
 if k=1 then 1 else if k= -1 then -1 else 0:=by
 by_cases H:k=1
 · subst k
   have P:=sin_pair 0 0
   norm_num at P
   rw [if_pos rfl]
   simpa [P,Real.pi_ne_zero] using (show (2/π)*(π/2)=1 by field_simp [Real.pi_ne_zero])
 by_cases J:k= -1
 · subst k
   have P:=sin_pair 0 0
   norm_num at P
   simp only [if_neg (by decide:(-1:ℤ)≠1),if_pos rfl,Int.cast_neg,Int.cast_one,neg_mul,Real.sin_neg,mul_neg,
     intervalIntegral.integral_neg]
   simp only [one_mul,if_true]
   rw [P]
   field_simp [Real.pi_ne_zero]
 have A:=int_cos_zero (k-1) (sub_ne_zero.mpr H)
 have B:=int_cos_zero (k+1) (by omega)
 rw [if_neg H,if_neg J]
 have E:(∫θ in (0:ℝ)..π,Real.sin θ*Real.sin ((k:ℝ)*θ))=
  (1/2:ℝ)*(∫θ in (0:ℝ)..π,Real.cos (((k-1:ℤ):ℝ)*θ)-Real.cos (((k+1:ℤ):ℝ)*θ)):=by
   rw [←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr
   intro θ _
   push_cast
   rw [sub_mul,one_mul,add_mul,one_mul,Real.cos_sub,Real.cos_add]
   ring
 have IC:IntervalIntegrable (fun θ:ℝ=>Real.cos (((k-1:ℤ):ℝ)*θ)) volume 0 π:=
   (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 π
 have ID:IntervalIntegrable (fun θ:ℝ=>Real.cos (((k+1:ℤ):ℝ)*θ)) volume 0 π:=
   (Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 π
 rw [E,intervalIntegral.integral_sub IC ID,A,B]
 ring

def angularAtom(d:Packet)(r:ℝ)(p:ℕ×ℕ)(θ:ℝ):ℝ:=
 (2/π)*Real.sin θ*pairSin d r θ p
lemma angularAtom_cont(d:Packet)(r:ℝ)(p:ℕ×ℕ):Continuous (angularAtom d r p):=by
 unfold angularAtom pairSin;fun_prop
lemma angularAtom_int(d:Packet)(r:ℝ)(p:ℕ×ℕ):Integrable (angularAtom d r p) angularMeasure:=by
 rw [angularMeasure,restrict_Ioo_eq_restrict_Ioc]
 exact ((angularAtom_cont d r p).intervalIntegrable 0 π).1
lemma angularAtom_bound(d:Packet){r:ℝ}(hr:0≤r)(p:ℕ×ℕ)(θ:ℝ):
 ‖angularAtom d r p θ‖≤(2/π)*pairMass d r p:=by
 unfold angularAtom
 rw [norm_mul,norm_mul,Real.norm_of_nonneg (by positivity)]
 calc _≤(2/π)*1*‖pairSin d r θ p‖:=
       mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
         (by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one θ) (by positivity)) (norm_nonneg _)
      _≤_:=by rw [mul_one];exact mul_le_mul_of_nonneg_left (pairSin_abs d hr θ p) (by positivity)
lemma angularAtom_integral_major(d:Packet){r:ℝ}(hr:0≤r)(p:ℕ×ℕ):
 (∫θ,‖angularAtom d r p θ‖ ∂angularMeasure)≤π*((2/π)*pairMass d r p):=by
 have C:=intervalIntegral.integral_mono_on Real.pi_pos.le
    ((angularAtom_cont d r p).norm.intervalIntegrable (μ:=volume) 0 π)
    (intervalIntegrable_const (μ:=volume) (c:=(2/π)*pairMass d r p))
    (fun θ _=>angularAtom_bound d hr p θ)
 rw [intervalIntegral.integral_of_le Real.pi_pos.le,intervalIntegral.integral_const] at C
 simpa [angularMeasure,restrict_Ioo_eq_restrict_Ioc,smul_eq_mul] using C
lemma actual_atom_angular_read(d:Packet)(r:ℝ)(p:ℕ×ℕ):
 (∫θ,angularAtom d r p θ ∂angularMeasure)=pairMass d r p*signedPick d p:=by
 unfold angularMeasure
 rw [restrict_Ioo_eq_restrict_Ioc,←intervalIntegral.integral_of_le Real.pi_pos.le]
 have E:(∫θ in (0:ℝ)..π,angularAtom d r p θ)=
    pairMass d r p*((2/π)*(∫θ in (0:ℝ)..π,Real.sin θ*Real.sin (freq d p*θ))):=by
   rw [←intervalIntegral.integral_const_mul,←intervalIntegral.integral_const_mul]
   apply intervalIntegral.integral_congr;intro θ _
   unfold angularAtom pairSin;ring
 rw [E,freq_int_cast,actual_sine_integer,signedPick_int_read]

#print axioms actual_sine_integer
#print axioms actual_atom_angular_read
end AdS5CFT4.SUSY.MarginalSpin
