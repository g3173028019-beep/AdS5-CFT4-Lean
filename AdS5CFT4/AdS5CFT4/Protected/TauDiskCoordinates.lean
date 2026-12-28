import AdS5CFT4.Protected.TauSigmaMetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Complex.Basic

/-! Exact nonlinear scalar target-space change of coordinates in the
two-derivative IIB action. For background τ₀=a+ib, b>0, use the
unit-disk coordinate w, τ=a+ib(1+w)/(1−w). The Jacobian is an
actual complex derivative; no linearized duality or assumed
nonlinear field redefinition. The equality is local and for the
original scalar sigma action, not the complete 10d action. -/
noncomputable section
namespace AdS5CFT4.Protected.Tau.Disk
open Complex Finset
open scoped BigOperators
def cayley(a b:ℝ)(w:ℂ):ℂ:=(a:ℂ)+Complex.I*(b:ℂ)*(1+w)/(1-w)
lemma disk_den {w:ℂ}(h:normSq w<1):1-w≠0:=by
  intro H
  have E:w=1:=by linear_combination -H
  rw [E,map_one] at h;exact lt_irrefl _ h
/-- The literal imaginary part of the fractional-linear map. -/
theorem imag_read(a b:ℝ)(w:ℂ):
    (cayley a b w).im=b*(1-normSq w)/normSq (1-w):=by
  unfold cayley
  simp only [Complex.add_im,Complex.ofReal_im,zero_add,Complex.div_im,Complex.mul_re,
    Complex.mul_im,Complex.I_re,Complex.I_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.add_re,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im,
    zero_mul,mul_zero,sub_zero,zero_add,one_mul,add_zero,zero_sub,Complex.normSq_apply]
  ring
theorem upper_half (a:ℝ){b:ℝ}(hb:0<b){w:ℂ}(h:normSq w<1):
    0<(cayley a b w).im:=by
  rw [imag_read]
  exact div_pos (mul_pos hb (sub_pos.mpr h)) (normSq_pos.mpr (disk_den h))
def jac(b:ℝ)(w:ℂ):ℂ:=2*Complex.I*(b:ℂ)/(1-w)^2
theorem actual_jacobian(a b:ℝ){w:ℂ}(h:normSq w<1):
    HasDerivAt (cayley a b) (jac b w) w:=by
  have H:=disk_den h
  have U:=((hasDerivAt_id' w).const_add 1).const_mul (Complex.I*(b:ℂ))
  have V:HasDerivAt (fun x:ℂ=>1-x) (-1) w:=by
    convert (hasDerivAt_const w (1:ℂ)).sub (hasDerivAt_id' w) using 1 <;>simp
  have J:=(U.fun_div V H).const_add (a:ℂ)
  unfold cayley jac
  convert J using 1
  field_simp [H]
  ring
lemma jac_norm(b:ℝ)(w:ℂ):
    normSq (jac b w)=4*b^2/(normSq (1-w))^2:=by
  unfold jac
  rw [normSq_div,normSq_mul,normSq_mul,map_pow]
  norm_num [normSq_apply]
  ring
/-- Pullback of the actual real upper-half-plane metric, arbitrary
complex tangent; normalization 4 is fixed by the fractional map. -/
theorem tangent_pullback(a:ℝ){b:ℝ}(hb:0<b){w:ℂ}(h:normSq w<1)(v:ℂ):
    normSq (deriv (cayley a b) w*v)/(cayley a b w).im^2=
      4*normSq v/(1-normSq w)^2:=by
  rw [(actual_jacobian a b h).deriv,imag_read,normSq_mul,jac_norm]
  have D:normSq (1-w)≠0:=(normSq_pos.mpr (disk_den h)).ne'
  have Q:1-normSq w≠0:=(sub_pos.mpr h).ne'
  field_simp [hb.ne',D,Q] <;>ring
def reJet{n:ℕ}(v:Fin n→ℂ):Jet n:=fun i=>(v i).re
def imJet{n:ℕ}(v:Fin n→ℂ):Jet n:=fun i=>(v i).im
def jetPair{n:ℕ}(g:Metric n)(v:Fin n→ℂ):ℝ:=
  contract g (reJet v) (reJet v)+contract g (imJet v) (imJet v)
lemma complex_bilinear (J u v:ℂ):
    (J*u).re*(J*v).re+(J*u).im*(J*v).im=
       normSq J*(u.re*v.re+u.im*v.im):=by
  simp only [Complex.mul_re,Complex.mul_im,Complex.normSq_apply];ring
lemma pair_scaled{n:ℕ}(g:Metric n)(J:ℂ)(v:Fin n→ℂ):
    jetPair g (fun i=>J*v i)=normSq J*jetPair g v:=by
  unfold jetPair contract reJet imJet
  simp only [←sum_add_distrib,Finset.mul_sum]
  apply sum_congr rfl;intro i hi;apply sum_congr rfl;intro j hj
  linear_combination g i j*complex_bilinear J (v i) (v j)
def lagDisk{n:ℕ}(g:Metric n)(w:ℂ)(v:Fin n→ℂ):ℝ:=
    -2*jetPair g v/(1-normSq w)^2
theorem original_sigma_pullback{n:ℕ}(g:Metric n)(a:ℝ){b:ℝ}(hb:0<b){w:ℂ}(h:normSq w<1)
    (v:Fin n→ℂ):
  sigma g (cayley a b w).im (reJet (fun i=>deriv (cayley a b) w*v i))
     (imJet (fun i=>deriv (cayley a b) w*v i))=lagDisk g w v:=by
  unfold sigma lagDisk
  change -jetPair g (fun i=>deriv (cayley a b) w*v i)/(2*(cayley a b w).im^2)=_
  rw [pair_scaled,(actual_jacobian a b h).deriv,jac_norm,imag_read]
  have D:normSq (1-w)≠0:=(normSq_pos.mpr (disk_den h)).ne'
  have Q:1-normSq w≠0:=(sub_pos.mpr h).ne'
  field_simp [hb.ne',D,Q] <;>ring
def canonicalW(x y:ℝ):ℂ:=((x:ℂ)+Complex.I*(y:ℂ))/2
def canonicalJet{n:ℕ}(p q:Jet n):Fin n→ℂ:=fun i=>canonicalW (p i) (q i)
lemma canonical_norm(x y:ℝ):normSq (canonicalW x y)=(x^2+y^2)/4:=by
  unfold canonicalW
  rw [normSq_div]
  norm_num [normSq_apply,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im]
  ring
lemma canonical_re(x y:ℝ):(canonicalW x y).re=x/2:=by
  simp [canonicalW,Complex.div_re,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;>ring
lemma canonical_im(x y:ℝ):(canonicalW x y).im=y/2:=by
  simp [canonicalW,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im] <;>ring
lemma canonical_pair{n:ℕ}(g:Metric n)(p q:Jet n):
    jetPair g (canonicalJet p q)=(contract g p p+contract g q q)/4:=by
  have E:reJet (canonicalJet p q)=(1/2:ℝ) • p:=by funext i;simp [reJet,canonicalJet,canonical_re];ring
  have F:imJet (canonicalJet p q)=(1/2:ℝ) • q:=by funext i;simp [imJet,canonicalJet,canonical_im];ring
  unfold jetPair
  rw [E,F,contract_scale,contract_scale]
  ring
def canonicalLag{n:ℕ}(g:Metric n)(x y:ℝ)(p q:Jet n):ℝ:=
  -(contract g p p+contract g q q)/(2*(1-(x^2+y^2)/4)^2)
theorem genuine_canonical_lag{n:ℕ}(g:Metric n)(a:ℝ){b:ℝ}(hb:0<b)(x y:ℝ)(h:x^2+y^2<4)
    (p q:Jet n):
  sigma g (cayley a b (canonicalW x y)).im
     (reJet (fun i=>deriv (cayley a b) (canonicalW x y)*canonicalJet p q i))
     (imJet (fun i=>deriv (cayley a b) (canonicalW x y)*canonicalJet p q i))=
       canonicalLag g x y p q:=by
  rw [original_sigma_pullback g a hb (by rw [canonical_norm];linarith),lagDisk,canonical_pair,canonical_norm]
  unfold canonicalLag
  have D:1-(x^2+y^2)/4≠0:=by linarith
  field_simp [D] <;>ring
#print axioms original_sigma_pullback
#print axioms genuine_canonical_lag
end AdS5CFT4.Protected.Tau.Disk
