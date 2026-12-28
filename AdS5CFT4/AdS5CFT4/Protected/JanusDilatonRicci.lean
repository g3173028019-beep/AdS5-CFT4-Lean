import AdS5CFT4.Protected.JanusDilatonMetric

/-! Genuine curved-slice Ricci, including all mixed coordinate rows.
The extra −3 term in the slice Einstein equation is computed from
the original AdS4 Poincare Christoffel derivatives, rather than
altering a flat-domain-wall Friedmann equation by hand. -/
noncomputable section
namespace AdS5CFT4.Protected.DilatonJanus
open AdS5CFT4.Moduli.RGWall Real Filter
open Ix
open scoped BigOperators Topology
def symbolJetU(A z d dd:ℝ):I→I→I→ℝ
 | r,b i,b j=>if i=j then -(dd+2*d^2)*eta i*exp (2*A)/z^2 else 0
 | b i,r,b j | b i,b j,r=>if i=j then dd else 0
 | _,_,_=>0
def symbolJetZ(A z d:ℝ):I→I→I→ℝ
 | r,b i,b j=>if i=j then 2*d*eta i*exp (2*A)/z^3 else 0
 | b k,b i,b j=> -sliceNum k i j/z^2
 | _,_,_=>0
lemma actual_symbol_U {A D:ℝ→ℝ}{u dd:ℝ}(z:ℝ)(h:HasDerivAt A (D u) u)(hD:HasDerivAt D dd u)
   (k a c:I):HasDerivAt (fun t=>symbol (A t) z (D t) k a c) (symbolJetU (A u) z (D u) dd k a c) u:=by
  cases k <;>cases a <;>cases c <;>simp only [symbol,symbolJetU]
  all_goals try split_ifs
  all_goals try exact hasDerivAt_const _ _
  all_goals try exact hD
  apply (((hD.neg.mul_const _).mul ((h.const_mul 2).exp)).div_const (z^2)).congr_deriv
  simp only [Pi.neg_apply];ring
lemma actual_symbol_Z (A d:ℝ){z:ℝ}(hz:0<z)(k a c:I):
   HasDerivAt (fun t=>symbol A t d k a c) (symbolJetZ A z d k a c) z:=by
  cases k <;>cases a <;>cases c <;>simp only [symbol,symbolJetZ]
  all_goals try split_ifs
  all_goals try exact hasDerivAt_const _ _
  · apply ((hasDerivAt_const z _).fun_div (hasDerivAt_pow 2 z) (pow_ne_zero _ hz.ne')).congr_deriv
    norm_num
    field_simp [hz.ne'] <;>ring
  · apply ((hasDerivAt_const z _).fun_div (hasDerivAt_id' z) hz.ne').congr_deriv
    simp
def symbolJet(A z d dd:ℝ)(i k a c:I):ℝ:=
 match i with
 | r=>symbolJetU A z d dd k a c
 | b j=>if j=q then symbolJetZ A z d k a c else 0
theorem genuine_symbol_derivs {A D:ℝ→ℝ}{u dd z:ℝ}(h:∀ᶠ t in 𝓝 u,HasDerivAt A (D t) t)
   (hu:HasDerivAt A (D u) u)(hD:HasDerivAt D dd u)(hz:0<z)(i k a c:I):
   coord i (fun t s=>christoffel A t s k a c) u z=symbolJet (A u) z (D u) dd i k a c:=by
  have EU:(fun t=>christoffel A t z k a c)=ᶠ[𝓝 u](fun t=>symbol (A t) z (D t) k a c):=
    h.mono (fun t ht=>actual_symbols ht hz k a c)
  have EZ:(fun s=>christoffel A u s k a c)=ᶠ[𝓝 z](fun s=>symbol (A u) s (D u) k a c):=
    (lt_mem_nhds hz).mono (fun s hs=>actual_symbols hu hs k a c)
  cases i
  · simp only [coord,symbolJet,EU.deriv_eq,(actual_symbol_U z hu hD k a c).deriv]
  · simp only [coord,symbolJet,EZ.deriv_eq,(actual_symbol_Z (A u) (D u) hz k a c).deriv]
def ricci(A:ℝ→ℝ)(u z:ℝ)(a c:I):ℝ:=sum5 (fun k=>
    coord k (fun t s=>christoffel A t s k a c) u z-coord c (fun t s=>christoffel A t s k a k) u z+
    sum5 (fun l=>christoffel A u z k k l*christoffel A u z l a c-
      christoffel A u z k c l*christoffel A u z l a k))
def ricciValue(A z d dd:ℝ):I→I→ℝ
 | r,r=> -4*(dd+d^2)
 | b i,b j=>if i=j then -(dd+4*d^2)*(eta i*exp (2*A)/z^2)-3*eta i/z^2 else 0
 | _,_=>0
theorem original_warp_ricci {A D:ℝ→ℝ}{u dd z:ℝ}(h:∀ᶠ t in 𝓝 u,HasDerivAt A (D t) t)
   (hu:HasDerivAt A (D u) u)(hD:HasDerivAt D dd u)(hz:0<z)(a c:I):
   ricci A u z a c=ricciValue (A u) z (D u) dd a c:=by
  unfold ricci
  simp only [genuine_symbol_derivs h hu hD hz,actual_symbols hu hz]
  cases a <;>cases c
  · simp [sum5,symbolJet,symbolJetU,symbolJetZ,symbol,ricciValue,Fin.sum_univ_four]
    ring
  · rename_i j
    fin_cases j <;>simp [sum5,symbolJet,symbolJetU,symbolJetZ,symbol,sliceNum,ricciValue,Fin.sum_univ_four,eta,dlt,q] <;>ring
  · rename_i j
    fin_cases j <;>simp [sum5,symbolJet,symbolJetU,symbolJetZ,symbol,sliceNum,ricciValue,Fin.sum_univ_four,eta,dlt,q] <;>ring
  · rename_i i j
    fin_cases i <;>fin_cases j <;>simp [sum5,symbolJet,symbolJetU,symbolJetZ,symbol,sliceNum,ricciValue,Fin.sum_univ_four,eta,dlt,q] <;>ring
#print axioms original_warp_ricci
end AdS5CFT4.Protected.DilatonJanus
