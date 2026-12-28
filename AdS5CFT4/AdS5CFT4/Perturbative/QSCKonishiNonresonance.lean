import AdS5CFT4.Perturbative.QSCMixedDetPhysical

/-! True Konishi twist-two spin-two charges on the
interval 4<Δ<5 (a finite weak/intermediate coupling
physical window, not quantized by this file). Their
differences avoid every positive even integer, while
odd-order collisions exist at difference one. The even
parity of the original source is therefore essential
for the large-u asymptotic construction. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Matrix BigOperators
open AdS5CFT4.Perturbative.QSC.Omega (hatCharges)
set_option backward.isDefEq.respectTransparency false

def kinM:Vec4:= ![2,1,0,-1]
def kinH(d:ℝ):Vec4:= ![(d:ℂ)/2,(d:ℂ)/2+1,-(d:ℂ)/2,1-(d:ℂ)/2]

theorem actual_kinM:kinM=tildeCharges 2 0 0:=by
  funext a
  fin_cases a <;> norm_num [kinM,tildeCharges]

theorem actual_kinH(d:ℝ):kinH d=hatCharges (d:ℂ) 2 0:=by
  funext a
  fin_cases a <;> simp [kinH,hatCharges] <;> ring

theorem kinH_real(d:ℝ)(i:Fin 4):(kinH d i).im=0:=by
  fin_cases i <;> simp [kinH,Complex.add_im,Complex.sub_im,Complex.div_im]

theorem kinH_m_regular(d:ℝ)(D:4<d)(E:d<5)(i a:Fin 4):kinH d i≠kinM a:=by
  intro H
  have T:=congrArg Complex.re H
  fin_cases i <;> fin_cases a <;>
    norm_num [kinH,kinM,Complex.div_re,Complex.sub_re,Complex.add_re] at T <;> linarith

theorem kinH_injective(d:ℝ)(D:4<d):Function.Injective (kinH d):=by
  intro a b H
  have T:=congrArg Complex.re H
  fin_cases a <;> fin_cases b <;>
    first | rfl | (exfalso; norm_num [kinH,Complex.div_re,Complex.add_re,Complex.sub_re] at T <;> linarith)

theorem kinH_even_nonresonant(d:ℝ)(D:4<d)(E:d<5)(n:ℕ)(N:0<n)(i j:Fin 4):
    kinH d i-2*(n:ℂ)≠kinH d j:=by
  intro H
  have T:=congrArg Complex.re H
  by_cases S:3≤n
  · have K:(3:ℝ)≤(n:ℝ):=by exact_mod_cast S
    fin_cases i <;> fin_cases j <;>
      norm_num [kinH,Complex.div_re,Complex.sub_re,Complex.add_re,Complex.mul_re] at T <;> linarith
  · have K:n=1∨n=2:=by omega
    rcases K with K|K <;> subst n <;> fin_cases i <;> fin_cases j <;>
      norm_num [kinH,Complex.div_re,Complex.sub_re,Complex.add_re] at T <;> linarith

theorem kinH_odd_resonance(d:ℝ):kinH d 1-1=kinH d 0:=by simp [kinH]

#print axioms kinH_m_regular
#print axioms kinH_injective
#print axioms kinH_even_nonresonant
end AdS5CFT4.Perturbative.QSC.MixedQ
