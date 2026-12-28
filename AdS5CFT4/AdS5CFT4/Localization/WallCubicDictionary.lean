import AdS5CFT4.Localization.WallCubicCartan
/-! The actual nonradial SU(3) cubic protected packet across the
finite-rank S wall. The three projected-direction derivatives are
taken under the original Gaussian; all trace and Vandermonde terms
cancel only after their signed sum. -/
noncomputable section
open Complex Real Finset MeasureTheory
namespace AdS5CFT4.Localization.WallAngular
open WallCartan WallHyper WallRootLimit WallGaussianPair WallHemisphere

def cubic(m:C 3):ℂ:=∑i:Fin 3,(coord m i:ℂ)^3
def pref(s:ℂ)(m:C 3):ℂ:=(I/s)^(3:ℕ)*z 3 s*W s⁻¹ m
def gj(k:Fin 4)(s:ℂ)(m:C 3)(i:Fin 3)(t:ℝ):ℂ:=
  (![g0,g1,g2,g3] k) (poly m) (B3 (coord m 0) (coord m 1) (coord m 2) i)
    (C3 (coord m 0) (coord m 1) (coord m 2) i) (d3 s m i) (e3 s) t

theorem first_fourier {s:ℂ}(S:0<s.re)(m:C 3)(i:Fin 3)(t:ℝ):
    moment 0 s m (dir i) t=pref s m*gj 0 s m i t:=by
  rw [base_shift S,shifted_packet]
  unfold pref gj
  norm_num;ring

theorem gj_D(s:ℂ)(m:C 3)(i:Fin 3)(k:Fin 3)(t:ℝ):
    HasDerivAt (gj k.castSucc s m i) (gj k.succ s m i t) t:=by
  fin_cases k
  · exact g0_D _ _ _ _ _ _
  · exact g1_D _ _ _ _ _ _
  · exact g2_D _ _ _ _ _ _

theorem all_jets{s:ℂ}(S:0<s.re)(m:C 3)(i:Fin 3)(k:ℕ)(K:k<4)(t:ℝ):
    moment k s m (dir i) t=pref s m*gj ⟨k,K⟩ s m i t:=by
  induction k generalizing t with
  |zero=>exact first_fourier S m i t
  |succ k IH=>
    have K':k<4:=by omega
    let j:Fin 3:=⟨k,by omega⟩
    have A:=moment_D k S m (dir i) t
    have B:= (gj_D s m i j t).const_mul (pref s m)
    have F:moment k s m (dir i)=fun u↦pref s m*gj j.castSucc s m i u:=funext (IH K')
    rw [F] at A
    exact A.unique B

theorem derivative_sum {s:ℂ}(S:0<s.re)(m:C 3):
    (∑i:Fin 3,moment 3 s m (dir i) 0)=pref s m*poly m*((-(q:ℂ)/s)^3*cubic m):=by
  simp_rw [all_jets S m _ 3 (by decide)]
  rw [←mul_sum]
  have T:(coord m 0:ℂ)+coord m 1+coord m 2=0:=by
    exact_mod_cast (show coord m 0+coord m 1+coord m 2=0 by simpa [Fin.sum_univ_three] using tracefree m)
  have E:∀i:Fin 3,(![(coord m 0:ℂ),coord m 1,coord m 2] i)=(coord m i:ℂ):=by intro i;fin_cases i <;>rfl
  change pref s m*(∑i:Fin 3,g3 (poly m) (B3 (coord m 0) (coord m 1) (coord m 2) i)
      (C3 (coord m 0) (coord m 1) (coord m 2) i) (d3 s m i) (e3 s) 0)=_
  have K:=cubic_cancel (coord m 0) (coord m 1) (coord m 2) (-(q:ℂ)/s) (e3 s) T
  simp_rw [E] at K
  unfold d3 cubic
  rw [base_poly m,K,Fin.sum_univ_three]
  ring

theorem cubic_fourier {s:ℂ}(S:0<s.re)(m:C 3):
    (∫x:C 3,chi x m*(cubic x*packet s x))=(I/s)^3*((I/s)^3*z 3 s*packet s⁻¹ m)*cubic m:=by
  have J(x:C 3):(∑i:Fin 3,jet 3 s m (dir i) x 0)=iq^3*(chi x m*(cubic x*packet s x)):=by
    unfold jet along cubic;simp only [dir_inner,Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,mul_pow]
    rw [sum_mul, mul_sum, mul_sum]
    apply sum_congr rfl;intro i _;ring
  have E:=derivative_sum S m
  unfold moment at E
  rw [←integral_finsetSum _ (fun i _↦jet_i 3 S m (dir i) 0)] at E
  simp_rw [J,integral_const_mul] at E
  have Q:iq≠0:=mul_ne_zero (by unfold q;exact_mod_cast (mul_ne_zero (by norm_num) Real.pi_ne_zero)) Complex.I_ne_zero
  apply mul_left_cancel₀ (pow_ne_zero 3 Q)
  rw [E]
  unfold pref packet
  have H:iq*(I/s)=-(q:ℂ)/s:=by unfold iq;rw [mul_div_assoc',mul_assoc,I_mul_I];ring
  rw [←H,mul_pow]
  ring

#print axioms all_jets
#print axioms cubic_fourier
end AdS5CFT4.Localization.WallAngular
