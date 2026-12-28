import AdS5CFT4.Localization.WoundLatitudeKernel
import AdS5CFT4.Localization.CircleLadderOrthogonal
/-! The actual locally norm-one scalar-winding Wilson circle with ν≥1:
the original finite kernel (ζ=1 of Eq.(4.9)–(4.11), 1804.02179)
and the actual two planar noncrossing ladder integrals yield the
finite harmonic-number coefficients. Non-ladder terms are not included. -/
noncomputable section
open Real Finset Set MeasureTheory intervalIntegral
namespace AdS5CFT4.Localization.WoundLatitude
open CircleLadder
def c0(ν:ℕ):ℝ:=(1-(ν:ℝ))/2
def c(ν k:ℕ):ℝ:=w k-ν
def harmonic(m:ℕ):ℝ:=∑k∈range m,1/w k
def harmonic2(m:ℕ):ℝ:=∑k∈range m,1/(w k)^2
theorem K_modes {ν:ℕ}(V:0<ν):K ν=cosine (ν-1) (c0 ν) (c ν):=by
  funext x
  rw [K_fourier]
  unfold cosine c0 c w
  rw [show range ν=range ((ν-1)+1) by congr 1;omega,sum_range_succ]
  have H:(↑(ν-1):ℝ)+1=ν:=by exact_mod_cast (show (ν-1)+1=ν by omega)
  rw [H,sub_self,zero_mul,add_zero]
theorem coeff_first(ν:ℕ):
    (∑k∈range (ν-1),c ν k/(w k)^2)=harmonic (ν-1)-ν*harmonic2 (ν-1):=by
  unfold harmonic harmonic2
  simp only [mul_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro k _
  unfold c;field_simp [(w_pos k).ne']
theorem coeff_second(ν:ℕ):
    (∑k∈range (ν-1),(c ν k/w k)^2)=(ν-1:ℕ)-2*(ν:ℝ)*harmonic (ν-1)+(ν:ℝ)^2*harmonic2 (ν-1):=by
  unfold harmonic harmonic2
  simp only [mul_sum,←sum_add_distrib,←sum_sub_distrib]
  rw [←show (∑_k∈range (ν-1),(1:ℝ))=(ν-1:ℕ) by simp,←sum_sub_distrib,←sum_add_distrib]
  apply sum_congr rfl;intro k _
  unfold c;field_simp [(w_pos k).ne'];ring
theorem cos_end(k:ℕ):cos (w k*T)=1:=by
  unfold w T
  rw [show ((k:ℝ)+1)*(2*π)=(↑(k+1:ℕ):ℝ)*(2*π) by push_cast;ring]
  simpa using cos_nat_mul_two_pi (k+1)
theorem G_end(m:ℕ)(a:ℝ)(b:ℕ→ℝ):G m a b T=a*T^2/2:=by simp [G,cos_end]
def oneLoop (ν:ℕ):ℝ:=(1/(8*π^2))*(∫x in (0:ℝ)..T,∫y in (0:ℝ)..x,K ν (x-y))
def twoLadder (ν:ℕ):ℝ:=(1/(64*π^4))*(pair12 (K ν) T+pair14 (K ν) T)
theorem one_exact {ν:ℕ}(V:0<ν):oneLoop ν=(1-(ν:ℝ))/8:=by
  unfold oneLoop
  rw [K_modes V,ordered_double_shift,sub_zero,prim_F,prim_G,G_end]
  unfold T c0;field_simp [pi_ne_zero]
theorem two_exact {ν:ℕ}(V:0<ν):twoLadder ν=(1-(ν:ℝ))^2/192+
    harmonic (ν-1)/(32*π^2)+(ν:ℝ)*(ν-2:ℝ)*harmonic2 (ν-1)/(64*π^2)-(ν-1:ℝ)/(64*π^2):=by
  unfold twoLadder
  rw [both_reduced (K_cont ν) (show 0≤T by unfold T;positivity) (K_reflect ν),
    K_modes V,prim_F,prim_G,prim_H,F_end,H_end,weighted_F_sq,coeff_first,coeff_second]
  unfold T c0
  rw [show (↑(ν-1):ℝ)=(ν:ℝ)-1 by exact Nat.cast_sub (show 1≤ν by omega)]
  field_simp [pi_ne_zero] <;> ring
#print axioms one_exact
#print axioms two_exact
end AdS5CFT4.Localization.WoundLatitude
