import AdS5CFT4.Moduli.JanusDyonStringWorldsheet
import AdS5CFT4.Protected.JanusDilatonAsymptotic
noncomputable section
open Real Filter
open scoped Topology
namespace AdS5CFT4.Moduli.JanusDyonString
open AdS5CFT4.Protected.DilatonJanus

def fromBranch(B:Branch):Profile:=⟨B.A,B.Ap,B.phi,B.pp,B.A_jet,B.A_second,B.phi_jet,B.phi_second⟩
/-- At a genuine asymptotically AdS end with finite dilaton, any
nonzero fixed charge mix has divergent squared slice tension. -/
lemma Profile.tail(B:Profile){a b s:ℝ}(ha:0≤a)(hb:0≤b)(hn:0<a+b){F:Filter ℝ}
 (hA:Tendsto B.A F atTop)(hphi:Tendsto B.phi F (𝓝 s)):
 Tendsto (B.W a b) F atTop:=by
 have C:Continuous (fun t:ℝ=>a*exp t+b*exp (-t)):=by fun_prop
 have H:=C.continuousAt.tendsto.comp hphi
 have P:0<a*exp s+b*exp (-s):=by
   rcases lt_or_eq_of_le ha with h|h
   · exact add_pos_of_pos_of_nonneg (mul_pos h (exp_pos _)) (mul_nonneg hb (exp_pos _).le)
   · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (exp_pos _).le) (mul_pos (by linarith) (exp_pos _))
 have E:=tendsto_exp_atTop.comp (hA.const_mul_atTop (by norm_num:0<(4:ℝ)))
 have J:=H.pos_mul_atTop P E
 apply J.congr
 intro u
 simp only [Function.comp_apply]
 unfold Profile.W Profile.plus Profile.minus
 rw [show 4*B.A u-B.phi u=4*B.A u+(-B.phi u) by ring,exp_add,exp_add]
 ring

theorem actual_unique_slice(B:Branch){a b:ℝ}(ha:0≤a)(hb:0≤b)(hn:0<a+b):
 ∃!u:ℝ,(fromBranch B).W1 a b u=0 ∧ ∀v,(fromBranch B).W a b u≤(fromBranch B).W a b v:=by
 obtain ⟨Aplus,Aminus⟩:=B.warp_both_ends
 obtain ⟨Pplus,Pminus⟩:=B.end_sources
 exact (fromBranch B).unique_stationary_min ha hb hn
   ((fromBranch B).tail ha hb hn Aplus Pplus) ((fromBranch B).tail ha hb hn Aminus Pminus)

lemma actual_y(B:Branch)(u:ℝ):exp (-2*B.A u)=B.y (B.inv u):=B.exp_warp (B.inv_spec u).1
lemma actual_mass_coeff_range(B:Branch)(u:ℝ):
 0≤(B.pp u)^2/(6*exp (-2*B.A u)) ∧ (B.pp u)^2/(6*exp (-2*B.A u))<1:=by
 have Y:=B.interior_y (B.inv_spec u).1
 rw [actual_y]
 have E:(B.pp u)^2/(6*B.y (B.inv u))=B.c^2*(B.y (B.inv u))^3/6:=by
   unfold Branch.pp Branch.speedP
   field_simp [Y.1.ne'] <;>ring
 rw [E]
 refine ⟨by exact div_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg Y.1.le _)) (by norm_num),?_⟩
 have T:=mul_le_mul_of_nonneg_left (pow_le_pow_left₀ Y.1.le Y.2 3) (sq_nonneg B.c)
 have K:B.c^2*B.y0^3/6=4*(B.y0-1)/B.y0:=by
   rw [show B.c^2=24*rootParam B.y0 by linarith [B.charge],rootParam]
   field_simp [B.y0_pos.ne'] <;>ring
 have Z:4*(B.y0-1)/B.y0<1:=(div_lt_iff₀ B.y0_pos).mpr (by linarith [B.hi])
 linarith

theorem actual_mass_range(B:Branch){a b u:ℝ}(ha:0≤a)(hb:0≤b)(hn:0<a+b)
 (h:(fromBranch B).W1 a b u=0):
 let V:ℝ→ℝ:=(fromBranch B).V a b
 2≤deriv (deriv V) u/(V u*exp (-2*B.A u)) ∧ deriv (deriv V) u/(V u*exp (-2*B.A u))<3:=by
 dsimp only
 have H:deriv (deriv ((fromBranch B).V a b)) u/((fromBranch B).V a b u*exp (-2*B.A u))=
   2+(B.pp u)^2/(6*exp (-2*B.A u)):=(fromBranch B).actual_normal_mass ha hb hn h
 rw [H]
 have T:=actual_mass_coeff_range B u
 constructor <;>linarith [T.1,T.2]
#print axioms actual_unique_slice
#print axioms actual_mass_coeff_range
#print axioms actual_mass_range
end AdS5CFT4.Moduli.JanusDyonString
