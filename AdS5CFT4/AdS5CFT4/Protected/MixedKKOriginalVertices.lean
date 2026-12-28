import AdS5CFT4.Protected.MixedKKMeasuredMetric
import AdS5CFT4.Protected.ChiralThreeDictionary
/-! Two actual normalized LMRS (2,p,p) vertices, sewn with the measured
inverse SO(6) harmonic metric. The scalar external points must be
separated. A single tree exchange tensor is not the full 22pp amplitude. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange
open RoundFive ChiralKK Real Witten Witten.Contact
def mixedCharges (n:ℕ):Charges:=⟨1,n+1,1,by omega,by omega,by omega⟩
lemma mixedSites(n:ℕ):sites (mixedCharges n)=2*((n:ℝ)+2)^2:=by
 unfold sites mixedCharges Charges.k₁ Charges.k₂ Charges.k₃
 push_cast;ring
theorem vertex {N:ℕ}(hn:0<N)(n:ℕ)(u v w:Six)(hu:scalar u u=0)(hv:scalar v v=0)(hw:scalar w w=0)
 {x y z:E4}(xy:x≠y)(yz:y≠z)(xz:x≠z):
 unitWitten N (mixedCharges n) u v w x y z=
 ((sqrt 2*((n:ℝ)+2)/N*angularShape (mixedCharges n).data x y z:ℝ):ℂ)*
 (scalar u v*scalar v w^(n+1)*scalar u w):=by
 rw [normalized_all hn _ _ _ _ hu hv hw xy yz xz,mixedSites,sqrt_mul (by norm_num:0≤(2:ℝ)),sqrt_sq (by positivity:0≤(n:ℝ)+2)]
 unfold tensorInvariant mixedCharges;simp
def sewn (N n:ℕ)(u v w z:Six):ℂ:=
 (((sqrt 2*((n:ℝ)+2)/N)^2:ℝ):ℂ)*(scalar u v*scalar w z)*exchangeTensor n u v w z
theorem sewn_read (N n:ℕ)(u v w z:Six):
 sewn N n u v w z=2*((n:ℂ)+2)^2/((N:ℂ)^2)*(scalar u v*scalar w z)*exchangeTensor n u v w z:=by
 unfold sewn;push_cast
 have h:((sqrt (2:ℝ):ℂ)^2)=2:=by exact_mod_cast Real.sq_sqrt (by norm_num:0≤(2:ℝ))
 rw [div_pow,mul_pow,h]
theorem selected_factor {N:ℕ}(hn:0<N)(n:ℕ):
 sewn N n em ep ep em=4*((n:ℂ)+2)/(((n:ℂ)+3)*(N:ℂ)^2):=by
 rw [sewn_read,tests.2.2.1,tests.2.2.2,one_mul]
 have q:=selected n
 rw [inverse_metric _ _ _ _ _ tests.1 tests.2.1] at q
 rw [q]
 have a:(n:ℂ)+2≠0:=by exact_mod_cast (show n+2≠0 by omega)
 have b:(n:ℂ)+3≠0:=by exact_mod_cast (show n+3≠0 by omega)
 have h:(N:ℂ)≠0:=by exact_mod_cast hn.ne'
 field_simp [a,b,h];ring
end AdS5CFT4.Protected.MixedExchange
#print axioms AdS5CFT4.Protected.MixedExchange.vertex
#print axioms AdS5CFT4.Protected.MixedExchange.selected_factor
