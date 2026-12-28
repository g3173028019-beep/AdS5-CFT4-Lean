import AdS5CFT4.Protected.S5HeatTraceMoments
/-! The scalar S5 harmonic spectrum (already independently measured
in S5SpectralHarmonicRank, historical receipt) is used here at the
level of its multiplicity and Laplace eigenvalue formulas. Because
the old OLean closure after reset is 39 modules, we expose that
binding separately, instead of restoring the entire old geometry
chain. This is the actual infinite spectral trace of those data,
not a finite truncation or formal theta derivative. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Heat
open MeasureTheory Real Complex
open AdS5CFT4.Localization.SphereYMHeat
open scoped SchwartzMap FourierTransform
def multiplicity(l:ℕ):ℝ:=(((l:ℝ)+2)^4-((l:ℝ)+2)^2)/12
def eigenvalue(l:ℕ):ℝ:=(l:ℝ)*(l+4)
def heatTerm(t:ℝ)(l:ℕ):ℂ:=((multiplicity l*Real.exp (-t*eigenvalue l):ℝ):ℂ)
def heatTrace(t:ℝ):ℂ:=∑' l:ℕ,heatTerm t l

def evenKernel(h:ℝ)(n:ℤ):ℂ:=base 4 (h*n)-(h:ℂ)^2*base 2 (h*n)
lemma moment_summable(k:ℕ)(h:ℝ)(H:0<h):Summable (fun n:ℤ=>base k (h*n)):=by
 have A:=schwartz_summable (scaled k h H) 0
 have B:=A.of_norm
 simpa only [zero_add,scaled_apply] using B
lemma evenKernel_summable(h:ℝ)(H:0<h):Summable (evenKernel h):=
 (moment_summable 4 h H).sub ((moment_summable 2 h H).mul_left ((h:ℂ)^2))

lemma evenKernel_even(h:ℝ):Function.Even (evenKernel h):=by
 intro n
 simp only [evenKernel,base_apply,Int.cast_neg,mul_neg]
 rw [show (-(h*(n:ℝ)))^4=(h*(n:ℝ))^4 by ring,show (-(h*(n:ℝ)))^2=(h*(n:ℝ))^2 by ring]
lemma evenKernel_zero(h:ℝ):evenKernel h 0=0:=by simp [evenKernel,base_apply]
lemma evenKernel_one(h:ℝ):evenKernel h 1=0:=by
 simp only [evenKernel,Int.cast_one,mul_one,base_apply,Complex.ofReal_mul,Complex.ofReal_pow]
 ring

theorem true_spectral_row(h:ℝ)(H:0<h)(l:ℕ):
 (h:ℂ)^4*12*heatTerm (h^2) l=
 (Real.exp (4*h^2):ℂ)*evenKernel h ((l:ℤ)+2):=by
 have E:-(h^2)*eigenvalue l=4*h^2-(h*((l:ℝ)+2))^2:=by unfold eigenvalue;ring
 unfold heatTerm evenKernel
 rw [E,sub_eq_add_neg,Real.exp_add]
 simp only [base_apply,Int.cast_add,Int.cast_natCast,Int.cast_ofNat,
   Complex.ofReal_mul,Complex.ofReal_pow,multiplicity,Complex.ofReal_sub,Complex.ofReal_div,
   Complex.ofReal_natCast,Complex.ofReal_ofNat,Complex.ofReal_exp]
 ring

theorem spectral_summable(h:ℝ)(H:0<h):Summable (heatTerm (h^2)):=by
 have S:Summable (fun l:ℕ=>evenKernel h ((l:ℤ)+2)):=(evenKernel_summable h H).comp_injective
     (show Function.Injective (fun l:ℕ=>(l:ℤ)+2) from by intro a b E; change (a:ℤ)+2=(b:ℤ)+2 at E;omega)
 have A:= (S.mul_left (Real.exp (4*h^2):ℂ)).mul_left (((h:ℂ)^4*12)⁻¹)
 apply A.congr
 intro l
 rw [←true_spectral_row h H l,←mul_assoc,inv_mul_cancel₀ (mul_ne_zero (pow_ne_zero _ (by exact_mod_cast H.ne')) (by norm_num)),one_mul]

theorem even_lattice_split(h:ℝ)(H:0<h):
 (∑' n:ℤ,evenKernel h n)=2*∑' l:ℕ,evenKernel h ((l:ℤ)+2):=by
 rw [tsum_int_eq_zero_add_two_mul_tsum_pnat (evenKernel_even h) (evenKernel_summable h H),evenKernel_zero,zero_add]
 congr 1
 have J:(∑' n:ℕ+,evenKernel h n)=(∑' n:ℕ,evenKernel h ((n:ℤ)+1)):=by
   simpa only [Nat.cast_add,Nat.cast_one] using
    (tsum_pnat_eq_tsum_succ (f:=fun n:ℕ=>evenKernel h (n:ℤ)))
 rw [J]
 have S:Summable (fun n:ℕ=>evenKernel h ((n:ℤ)+1)):=
   (evenKernel_summable h H).comp_injective (show Function.Injective (fun l:ℕ=>(l:ℤ)+1) from by intro a b E; change (a:ℤ)+1=(b:ℤ)+1 at E;omega)
 rw [←S.sum_add_tsum_nat_add 1,Finset.sum_range_one]
 simp only [Nat.cast_zero,zero_add,evenKernel_one,nsmul_eq_mul]
 congr 1

theorem actual_heat_lattice(h:ℝ)(H:0<h):
 (h:ℂ)^5*heatTrace (h^2)=(Real.exp (4*h^2):ℂ)/24*(lattice 4 h-(h:ℂ)^2*lattice 2 h):=by
 have S:=spectral_summable h H
 have T:=evenKernel_summable h H
 have E:(h:ℂ)^4*12*heatTrace (h^2)=(Real.exp (4*h^2):ℂ)*∑' l:ℕ,evenKernel h ((l:ℤ)+2):=by
   unfold heatTrace
   rw [←tsum_mul_left,←tsum_mul_left]
   congr 1
   funext l
   exact true_spectral_row h H l
 have F:(lattice 4 h-(h:ℂ)^2*lattice 2 h)=(h:ℂ)*∑' n:ℤ,evenKernel h n:=by
   unfold lattice evenKernel
   rw [(moment_summable 4 h H).tsum_sub ((moment_summable 2 h H).mul_left _),tsum_mul_left]
   ring
 rw [F,even_lattice_split h H]
 linear_combination (h:ℂ)/12*E

#print axioms true_spectral_row
#print axioms spectral_summable
#print axioms actual_heat_lattice
end AdS5CFT4.Protected.S5Heat
