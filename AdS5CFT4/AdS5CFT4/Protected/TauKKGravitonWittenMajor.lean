import AdS5CFT4.Protected.MixedKKSpinTwoContact
import AdS5CFT4.Protected.TauKKGravitonVertex
/-! Non-extremal massive TT Witten vertex in the chosen highest
KK channel. Unlike the earlier mixed scalar 2,p critical projected
integral, the entire unprojected joint absolute integral exists.
This follows from the original scalar derivative denominator and
an ordinary non-extremal positive three-leg contact majorant. -/
noncomputable section
namespace AdS5CFT4.Protected.KK.ThreeForm.TauGraviton.WittenRead
open Real MeasureTheory Witten Witten.Contact Witten.VectorExchange EinsteinShear
open AdS5CFT4.Protected.MixedExchange
open scoped Topology

def markedData(k l:ℕ):Data 4:=⟨3,(l:ℝ)+2,(k:ℝ)+2,by norm_num,by positivity,by positivity,by norm_num;linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) l]⟩
def majorData(k l:ℕ):Data 4:=⟨2,(l:ℝ)+2,(k:ℝ)+2,by norm_num,by positivity,by positivity,by norm_num;linarith [Nat.cast_nonneg (α:=ℝ) k,Nat.cast_nonneg (α:=ℝ) l]⟩

lemma marked_read(k l:ℕ):(markedData k l).a=((k+5:ℕ):ℝ)∧(markedData k l).b=((l+5:ℕ):ℝ)∧
 (markedData k l).c=((k+l+4:ℕ):ℝ)∧2*(markedData k l).u-1=((2*(k+l)+9:ℕ):ℝ)∧
 (markedData k l).s=((k+l+10:ℕ):ℝ):=by
 norm_num [markedData,Data.a,Data.b,Data.c,Data.u,Data.s]
 <;> ring_nf <;> simp

lemma major_read(k l:ℕ):(majorData k l).a=((k+4:ℕ):ℝ)∧(majorData k l).b=((l+4:ℕ):ℝ)∧
 (majorData k l).c=((k+l+4:ℕ):ℝ)∧2*(majorData k l).u-1=((2*(k+l)+7:ℕ):ℝ):=by
 norm_num [majorData,Data.a,Data.b,Data.c,Data.u]
 <;> ring_nf <;> simp

def markedDensity(k l:ℕ)(a b:E4)(i j:Fin 4)(Z:Point 4):ℝ:=
 num i j Z.2 a b*frameDensity (markedData k l) a b Z

lemma frame_shift(k l:ℕ)(a b x:E4){z:ℝ}(hz:0<z):
 frameDensity (markedData k l) a b (z,x)=
 z^2/(den z x a*den z x b)*frameDensity (majorData k l) a b (z,x):=by
 have A:=den_pos hz x a
 have B:=den_pos hz x b
 rw [frame_factor _ a b x hz,frame_factor _ a b x hz]
 change z^(2*(markedData k l).u-1)*((den z x a)^(-(markedData k l).a)*(den z x b)^(-(markedData k l).b))=
   z^2/(den z x a*den z x b)*(z^(2*(majorData k l).u-1)*
     ((den z x a)^(-(majorData k l).a)*(den z x b)^(-(majorData k l).b)))
 rw [(marked_read k l).1,(marked_read k l).2.1,(marked_read k l).2.2.2.1,
   (major_read k l).1,(major_read k l).2.1,(major_read k l).2.2.2]
 simp only [rpow_neg A.le,rpow_neg B.le,rpow_natCast]
 rw [show 2*(k+l)+9=(2*(k+l)+7)+2 by omega,pow_add,show k+5=k+4+1 by omega,
   show l+5=l+4+1 by omega,pow_succ,pow_succ]
 field_simp [A.ne',B.ne']
 ring

lemma coordinate_bound{z:ℝ}(hz:0<z)(i:Fin 4)(u a:E4):z*|u i-a i|≤den z u a:=by
 have E:|u i-a i|≤dist u a:=by simpa [dist_eq_norm] using PiLp.norm_apply_le (u-a) i
 unfold den;nlinarith only [mul_le_mul_of_nonneg_left E hz.le,sq_nonneg (z-dist u a),sq_nonneg z,sq_nonneg (dist u a)]

lemma pointwise_major(k l:ℕ)(a b x:E4){z:ℝ}(hz:0<z)(i j:Fin 4):
 ‖markedDensity k l a b i j (z,x)‖≤frameDensity (majorData k l) a b (z,x):=by
 have A:=den_pos hz x a
 have B:=den_pos hz x b
 have W:0≤frameDensity (majorData k l) a b (z,x):=by
  rw [frame_factor _ a b x hz];positivity
 have H:=mul_le_mul (coordinate_bound hz i x a) (coordinate_bound hz j x b) (by positivity) A.le
 unfold markedDensity
 dsimp only
 rw [frame_shift k l a b x hz,Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (by positivity) W),num,abs_mul]
 have E:|x i-a i| * |x j-b j| * (z^2/(den z x a*den z x b))≤1:=by
   rw [←mul_div_assoc]
   apply (div_le_iff₀ (by positivity)).mpr
   nlinarith only [H]
 calc _= (|x i-a i| * |x j-b j| * (z^2/(den z x a*den z x b)))*frameDensity (majorData k l) a b (z,x):=by ring
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right E W

theorem actual_marked_L1(k l:ℕ){a b:E4}(ab:a≠b)(i j:Fin 4):
 Integrable (markedDensity k l a b i j) (halfSpace 4):=by
 apply (frame_integrable (majorData k l) ab).mono'
   (by apply Measurable.aestronglyMeasurable;unfold markedDensity num frameDensity Kraw;fun_prop)
 have hz:∀ᵐ Z:Point 4 ∂(halfSpace 4),0<Z.1:=
  Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem (μ:=volume) measurableSet_Ioi)
 filter_upwards [hz] with Z hZ
 exact pointwise_major k l a b Z.2 hZ i j

def physicalDensity(k l:ℕ)(a b:E4)(i j:Fin 4)(Z:Point 4):ℝ:=
 Z.1^(-(5:ℝ))*Z.1^2*Z.1^((k:ℝ)+l+4)*
 (dir (VectorVertex.actualK ((k:ℝ)+4) (coord 0 a)) (coord Z.1 Z.2) i.succ*
  dir (VectorVertex.actualK ((l:ℝ)+4) (coord 0 b)) (coord Z.1 Z.2) j.succ)

lemma grad_read(k:ℕ)(x a:E4){z:ℝ}(hz:0<z)(i:Fin 4):
 dir (VectorVertex.actualK ((k:ℝ)+4) (coord 0 a)) (coord z x) i.succ=
 -2*((k:ℝ)+4)*(x i-a i)/(den z x a)*(z/den z x a)^(k+4):=by
 have H:=VectorVertex.actual_grad (p:=((k:ℝ)+4)) (x:=coord z x) (a:=coord 0 a) (by simpa only [coord0] using hz) (coord0 0 a) i
 rw [H]
 unfold VectorVertex.actualK VectorExchange.K den
 simp only [coord0,coordS,qcoord,sub_zero]
 rw [show (k:ℝ)+4=((k+4:ℕ):ℝ) by push_cast;rfl,rpow_natCast]

theorem actual_physical_density(k l:ℕ)(a b:E4)(i j:Fin 4)(Z:Point 4)(hz:0<Z.1):
 physicalDensity k l a b i j Z=4*((k:ℝ)+4)*((l:ℝ)+4)*markedDensity k l a b i j Z:=by
 rcases Z with ⟨z,x⟩
 unfold physicalDensity markedDensity
 dsimp only at *
 rw [grad_read k x a hz i,grad_read l x b hz j,frame_factor _ a b x hz,
   (marked_read k l).1,(marked_read k l).2.1,(marked_read k l).2.2.2.1]
 change _=4*((k:ℝ)+4)*((l:ℝ)+4)*(num i j x a b*(z^((2*(k+l)+9:ℕ):ℝ)*
   ((den z x a)^(-((k+5:ℕ):ℝ))*(den z x b)^(-((l+5:ℕ):ℝ)))))
 rw [rpow_neg hz.le,show (5:ℝ)=(5:ℕ) by norm_num,rpow_natCast,
   show (k:ℝ)+l+4=((k+l+4:ℕ):ℝ) by push_cast;rfl,rpow_natCast]
 simp only [rpow_neg (den_pos hz x a).le,rpow_neg (den_pos hz x b).le,rpow_natCast,
   pow_add,div_pow,num]
 field_simp [(den_pos hz x a).ne',(den_pos hz x b).ne',hz.ne']
 ring

#print axioms actual_marked_L1
#print axioms actual_physical_density
end AdS5CFT4.Protected.KK.ThreeForm.TauGraviton.WittenRead
