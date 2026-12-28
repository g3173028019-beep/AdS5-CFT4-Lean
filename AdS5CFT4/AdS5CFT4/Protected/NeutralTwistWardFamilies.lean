import AdS5CFT4.Protected.NeutralTwistActualGauss
import AdS5CFT4.Protected.NeutralTwistAtomicLimit
import AdS5CFT4.Protected.NeutralTwistWardCoefficients
/-! All six ordinary leading-collinear families inside a single
2222 singlet-long supermultiplet: three singlet even-spin, two
15 odd-spin (chosen crossing orientation), one 20-prime. The
different R representations 84,175,105 have zero leading
coefficient of this one long atomic branch. This is not a
diagonalization of the full neutral finite-color mixing matrix. -/
noncomputable section
namespace AdS5CFT4.Protected.NeutralTwist
open Real Filter
open scoped Topology
open AdS5CFT4.SUSY.Long2222 (atomic)
open AdS5CFT4.SUSY.PositiveBlock (series)
open AdS5CFT4.SUSY.RChannel (wardCoeff)

def atomicStrip(h:ℝ)(ell:ℕ)(z w:ℝ):ℂ:=
 atomic ((2*h-(ell:ℝ):ℝ):ℂ) ell z w/(((z*w)^(h-ell:ℝ):ℝ):ℂ)
def colFamily(h:ℝ)(ell:ℕ)(z:ℝ):ℝ:=z^ell*series h z
def singletFamilies(h:ℝ)(ell:ℕ)(z:ℝ):ℝ:=
 colFamily h ell z+singletMiddle h*colFamily (h+2) (ell+2) z+
 singletTop h*colFamily (h+4) (ell+4) z
def adjointFamilies(h:ℝ)(ell:ℕ)(z:ℝ):ℝ:=
 colFamily (h+1) (ell+1) z+adjointTop h*colFamily (h+3) (ell+3) z

theorem actual_singlet_families{h z:ℝ}(ell:ℕ)(hh:(ell:ℝ)+1≤h)
 (hz:0<z)(hz1:z<1):
 Tendsto (fun w:ℝ=>(singWeight z w:ℂ)*atomicStrip h ell z w) (𝓝[>] (0:ℝ))
 (𝓝 (singletFamilies h ell z:ℂ)):=by
 have P:Continuous (fun w:ℝ=>singWeight z w):=by simp only [singWeight,wardCoeff];fun_prop
 have E:=Complex.continuous_ofReal.continuousAt.tendsto.comp
  (P.continuousAt (x:=(0:ℝ))).tendsto
 have T:= (E.mono_left nhdsWithin_le_nhds).mul (actual_collinear_atomic ell hh hz hz1)
 rw [(actual_lightcone_R z).1,←Complex.ofReal_mul] at T
 have A:0<h:=by linarith [show 0≤(ell:ℝ) by positivity]
 have F:(1-z+z^2/6)*(z^ell*series (h+2) z)=singletFamilies h ell z:=by
   unfold singletFamilies colFamily
   simp only [pow_add]
   linear_combination z^ell*actual_singlet_series A hz.le hz1
 rw [F] at T
 exact T

theorem actual_adjoint_families{h z:ℝ}(ell:ℕ)(hh:(ell:ℝ)+1≤h)
 (hz:0<z)(hz1:z<1):
 Tendsto (fun w:ℝ=>(adjWeight z w:ℂ)*atomicStrip h ell z w) (𝓝[>] (0:ℝ))
 (𝓝 (adjointFamilies h ell z:ℂ)):=by
 have P:Continuous (fun w:ℝ=>adjWeight z w):=by simp only [adjWeight,wardCoeff];fun_prop
 have E:=Complex.continuous_ofReal.continuousAt.tendsto.comp
  (P.continuousAt (x:=(0:ℝ))).tendsto
 have T:= (E.mono_left nhdsWithin_le_nhds).mul (actual_collinear_atomic ell hh hz hz1)
 rw [(actual_lightcone_R z).2.1,←Complex.ofReal_mul] at T
 have A:0<h:=by linarith [show 0≤(ell:ℝ) by positivity]
 have F:z*(1-z/2)*(z^ell*series (h+2) z)=adjointFamilies h ell z:=by
   unfold adjointFamilies colFamily
   simp only [pow_add]
   linear_combination z^ell*actual_adjoint_series A hz.le hz1
 rw [F] at T
 exact T

theorem actual_charge_family{h z:ℝ}(ell:ℕ)(hh:(ell:ℝ)+1≤h)
 (hz:0<z)(hz1:z<1):
 Tendsto (fun w:ℝ=>(chargeWeight z w:ℂ)*atomicStrip h ell z w) (𝓝[>] (0:ℝ))
 (𝓝 ((((1/2:ℝ)*colFamily (h+2) (ell+2) z):ℝ):ℂ)):=by
 have P:Continuous (fun w:ℝ=>chargeWeight z w):=by simp only [chargeWeight,wardCoeff];fun_prop
 have E:=Complex.continuous_ofReal.continuousAt.tendsto.comp
  (P.continuousAt (x:=(0:ℝ))).tendsto
 have T:= (E.mono_left nhdsWithin_le_nhds).mul (actual_collinear_atomic ell hh hz hz1)
 rw [(actual_lightcone_R z).2.2.1,←Complex.ofReal_mul] at T
 have F:z^2/2*(z^ell*series (h+2) z)=(1/2:ℝ)*colFamily (h+2) (ell+2) z:=by
   unfold colFamily
   rw [pow_add]
   ring
 rw [F] at T
 exact T

theorem actual_other_R_zero{h z:ℝ}(ell:ℕ)(hh:(ell:ℝ)+1≤h)
 (hz:0<z)(hz1:z<1):
 ∀j:Fin 3,Tendsto (fun w:ℝ=>(wardCoeff z w (2,j):ℂ)*atomicStrip h ell z w)
  (𝓝[>] (0:ℝ)) (𝓝 0):=by
 intro j
 have P:Continuous (fun w:ℝ=>wardCoeff z w (2,j)):=by fin_cases j <;>simp only [wardCoeff] <;>fun_prop
 have E:=Complex.continuous_ofReal.continuousAt.tendsto.comp
  (P.continuousAt (x:=(0:ℝ))).tendsto
 have T:= (E.mono_left nhdsWithin_le_nhds).mul (actual_collinear_atomic ell hh hz hz1)
 have V:wardCoeff z 0 (2,j)=0:=by fin_cases j <;>simp [wardCoeff]
 rw [V,Complex.ofReal_zero,zero_mul] at T
 exact T

#print axioms actual_singlet_families
#print axioms actual_adjoint_families
#print axioms actual_charge_family
#print axioms actual_other_R_zero
end AdS5CFT4.Protected.NeutralTwist
