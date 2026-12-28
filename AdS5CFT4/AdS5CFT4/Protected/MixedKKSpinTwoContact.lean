import AdS5CFT4.Protected.ContactSecondProject
import AdS5CFT4.Protected.MixedKKVectorContact
/-! Genuine mixed (2,p,p+2) spin-two vertex in the infinity frame,
defined by first integrating four spatial coordinates at each z>0.
Both actual scalar derivatives and inverse metrics are retained.
This is the projected, iterated Witten integral; do not identify
it with a five-dimensional unprojected absolute Lebesgue integral. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.SpinTwo
open Real MeasureTheory Witten Witten.Contact Witten.VectorExchange
open Witten.Contact.Second
def density(n:ℕ)(a b:E4)(i j:Fin 4)(Z:Point 4):ℝ:=
 Z.1^(-(5:ℝ))*Z.1^4*Z.1^((n:ℝ)+2)*
 (dir (VectorVertex.actualK 2 (coord 0 a)) (coord Z.1 Z.2) i.succ*
 dir (VectorVertex.actualK ((n:ℝ)+2) (coord 0 b)) (coord Z.1 Z.2) j.succ)
private lemma grad_read(k:ℕ)(x a:E4){z:ℝ}(hz:0<z)(i:Fin 4):
 dir (VectorVertex.actualK (k:ℝ) (coord 0 a)) (coord z x) i.succ=
  -2*(k:ℝ)*(x i-a i)/(EinsteinShear.den z x a)*(z/EinsteinShear.den z x a)^k:=by
 have H:=VectorVertex.actual_grad (p:=(k:ℝ)) (x:=coord z x) (a:=coord 0 a) (by simpa only [coord0] using hz) (coord0 0 a) i
 rw [H]
 unfold VectorVertex.actualK VectorExchange.K EinsteinShear.den
 simp only [coord0,coordS,qcoord,sub_zero,rpow_natCast]
private lemma density_core(n:ℕ)(a b:E4)(i j:Fin 4){z:ℝ}(hz:0<z)(x:E4):
 density n a b i j (z,x)=8*((n:ℝ)+2)*z^(2*n+5)*Second.core n z a b i j x:=by
 unfold density;dsimp only
 have A:=grad_read 2 x a hz i
 have B:=grad_read (n+2) x b hz j
 push_cast at A B
 rw [A,B]
 push_cast
 let U:=EinsteinShear.den z x a
 let V:=EinsteinShear.den z x b
 have hU:0<U:=EinsteinShear.den_pos hz _ _
 have hV:0<V:=EinsteinShear.den_pos hz _ _
 rw [rpow_neg hz.le,show (5:ℝ)=((5:ℕ):ℝ) by norm_num,rpow_natCast,show (n:ℝ)+2=((n+2:ℕ):ℝ) by push_cast;rfl,rpow_natCast]
 rw [show ((n+2:ℕ):ℝ)=(n:ℝ)+2 by push_cast;rfl]
 unfold Second.core EinsteinShear.num
 change (z^5)⁻¹*z^4*z^(n+2)*(-2*(2:ℝ)*(x i-a i)/U*(z/U)^2*(-2*((n:ℝ)+2)*(x j-b j)/V*(z/V)^(n+2)))=
 8*((n:ℝ)+2)*z^(2*n+5)*((x i-a i)*(x j-b j)/(U^3*V^(n+3)))
 rw [show 2*n+5=n+n+5 by omega]
 simp only [pow_add,div_pow]
 field_simp [hU.ne',hV.ne',hz.ne'] <;>ring
private lemma frame_core(n:ℕ)(a b:E4)(i j:Fin 4){z:ℝ}(hz:0<z)(x:E4):
 EinsteinShear.num i j x a b*frameDensity (data n) a b (z,x)=z^(2*n+5)*Second.core n z a b i j x:=by
 rw [frame_factor _ a b x hz,(data_read n).1,(data_read n).2.1,(data_read n).2.2.2.2,
    show 2*((n:ℝ)+3)-1=((2*n+5:ℕ):ℝ) by push_cast;ring,rpow_natCast]
 unfold Second.core EinsteinShear.den
 rw [rpow_neg (by positivity),rpow_neg (by positivity),
  show (n:ℝ)+3=((n+3:ℕ):ℝ) by push_cast;rfl,rpow_natCast]
 norm_num only [rpow_ofNat]
 rw [div_eq_mul_inv,mul_inv];ring
lemma physical_density(n:ℕ)(a b:E4)(i j:Fin 4){Z:Point 4}(hz:0<Z.1):
 density n a b i j Z=8*((n:ℝ)+2)*EinsteinShear.num i j Z.2 a b*frameDensity (data n) a b Z:=by
 rcases Z with ⟨z,x⟩
 rw [density_core n a b i j hz x]
 have I:=frame_core n a b i j hz x
 dsimp only
 linear_combination -(8*((n:ℝ)+2))*I
def depth(n:ℕ)(a b:E4)(i j:Fin 4)(z:ℝ):ℝ:=∫ u:E4,density n a b i j (z,u)
lemma depth_read(n:ℕ){z:ℝ}(hz:0<z)(a b:E4)(i j:Fin 4):
 depth n a b i j z=8*((n:ℝ)+2)*slice n a b i j z:=by
 unfold depth slice;rw [←integral_const_mul]
 apply integral_congr_ae;exact ae_of_all _ (fun u=>by dsimp only;rw [physical_density n a b i j (Z:=(z,u)) hz];ring)
lemma contact_value(n:ℕ):contactCoefficient (data n)=π^2/(4*((n:ℝ)+2)*((n:ℝ)+3)):=by
 unfold contactCoefficient
 rw [(data_read n).1,(data_read n).2.1,(data_read n).2.2.1,(data_read n).2.2.2.2]
 simp only [data,Data.c]
 norm_num [Gamma_nat_eq_factorial]
 have h:0<(n:ℝ)+2:=by positivity
 have h':0<(n:ℝ)+3:=by positivity
 rw [show (n:ℝ)+2+2=((n:ℝ)+3)+1 by ring,Gamma_add_one h'.ne',show (n:ℝ)+3=((n:ℝ)+2)+1 by ring,Gamma_add_one h.ne']
 field_simp [h.ne',h'.ne',(Gamma_pos_of_pos h).ne'] <;>ring
def rawSpinCoeff(n:ℕ):ℝ:=4*π^2*((n:ℝ)+2)/(((n:ℝ)+3)*((n:ℝ)+4)*((n:ℝ)+5))
theorem actual_iterated(n:ℕ){a b:E4}(ab:a≠b){i j:Fin 4}(ij:i≠j):
 Integrable (depth n a b i j) rayMeasure ∧
 (∫ z,depth n a b i j z ∂rayMeasure)=
 -rawSpinCoeff n*(b i-a i)*(b j-a j)/(dist a b)^2:=by
 obtain ⟨L,H⟩:=iterated_mark n ab ij
 have E:depth n a b i j=ᵐ[rayMeasure] fun z=>8*((n:ℝ)+2)*slice n a b i j z:=
   (ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=(0:ℝ)))).mono (fun z hz=>depth_read n hz a b i j)
 refine ⟨(L.const_mul _).congr E.symm,?_⟩
 rw [integral_congr_ae E,integral_const_mul,H,contact_value n,(data_read n).2.2.1]
 norm_num [data,rawSpinCoeff,rpow_neg dist_nonneg,rpow_two]
 field_simp [(dist_pos.mpr ab).ne'] <;>ring
end AdS5CFT4.Protected.MixedExchange.SpinTwo
#print axioms AdS5CFT4.Protected.MixedExchange.SpinTwo.actual_iterated
