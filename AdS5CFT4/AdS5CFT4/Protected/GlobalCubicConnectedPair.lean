import AdS5CFT4.Protected.GlobalCubicConnectedRoutes
import AdS5CFT4.Protected.GlobalScalarCubicExchangeSecondOrder
noncomputable section
namespace AdS5CFT4.Protected.GlobalCubicExchange
open Real Finset AdS5CFT4.Moduli.GlobalKG
open AdS5CFT4.Protected.GlobalKKResonance
open scoped BigOperators

def downRead(m:Fin 3):ℝ:=if 2≤m.val then read2 (m.val-2) 1 (normalAAB (stateBasis m.val 0)) else 0
def upRead(m:Fin 3):ℝ:=read2 (m.val+2) 1 (normalAAB (stateBasis m.val 0))
def diagRead(m:Fin 3):ℝ:=read2 m.val 1 (normalAAB (stateBasis m.val 0))
lemma read_squares(m:Fin 3):downRead m^2=(m.val:ℝ)*((m.val:ℝ)-1) ∧ upRead m^2=((m.val:ℝ)+1)*((m.val:ℝ)+2) ∧ diagRead m^2=4*(m.val:ℝ)^2:=by
 fin_cases m <;> norm_num [downRead,upRead,diagRead,actual_read2,actual_ground_routes.1,actual_ground_routes.2.1,actual_ground_routes.2.2,stateBasis,Pi.smul_apply,smul_eq_mul,mul_pow,sq_sqrt (by norm_num:0≤(2:ℝ)),sq_sqrt (by norm_num:0≤(3:ℝ))]
def modeSecond(Δ Ω g I:ℝ)(m:Fin 3):ℝ:=(g*I/2)^2*(downRead m^2/(2*Δ-Ω)-upRead m^2/(2*Δ+Ω)-diagRead m^2/Ω)
def connected(Δ Ω g I:ℝ):ℝ:=modeSecond Δ Ω g I 2-2*modeSecond Δ Ω g I 1+modeSecond Δ Ω g I 0
theorem actual_mode_connected(Δ Ω g I:ℝ):connected Δ Ω g I=(g*I/2)^2*(2/(2*Δ-Ω)-2/(2*Δ+Ω)-8/Ω):=by
 have A:=read_squares 0;have B:=read_squares 1;have C:=read_squares 2
 unfold connected modeSecond
 rw [A.1,A.2.1,A.2.2,B.1,B.2.1,B.2.2,C.1,C.2.1,C.2.2]
 norm_num <;>ring

def mixedUp(m:Fin 3):ℝ:=read2 (m.val+1) 1 (mixedAA (stateBasis m.val 0))
def mixedDown(m:Fin 3):ℝ:=if m.val=0 then 0 else read2 (m.val-1) 1 (mixedAA (stateBasis m.val 0))
lemma mixed_squares(m:Fin 3):mixedUp m^2=(m.val:ℝ)+1 ∧ mixedDown m^2=m.val:=by
 fin_cases m <;>norm_num [mixedUp,mixedDown,actual_read2,actual_mixed_routes.1,actual_mixed_routes.2.1,actual_mixed_routes.2.2,stateBasis,Pi.smul_apply,smul_eq_mul,sq_sqrt (by norm_num:0≤(2:ℝ)),sq_sqrt (by norm_num:0≤(3:ℝ))]
/-- All fixed additional channels are affine in the ground occupation. Coefficients include exact grouped overlap squares and energy denominators. -/
def spectatorMode(c d e:ℝ)(m:Fin 3):ℝ:=c*mixedUp m^2+d*mixedDown m^2+e
theorem actual_affine_cancel(c d e:ℝ):spectatorMode c d e 2-2*spectatorMode c d e 1+spectatorMode c d e 0=0:=by
 unfold spectatorMode
 rw [(mixed_squares 0).1,(mixed_squares 0).2,(mixed_squares 1).1,(mixed_squares 1).2,(mixed_squares 2).1,(mixed_squares 2).2]
 norm_num <;>ring
/-- Two excited A labels act on the auxiliary vacuum, leaving the distinguished ground occupation exactly unchanged. -/
def spectatorKet{ι:Type*}(m:ℕ)(F:ι→ℝ):ℕ×ι→ℝ:=fun x=>if x.1=m then F x.2 else 0
lemma actual_spectator_read{ι:Type*}(m:ℕ)(F:ι→ℝ)(x:ι):spectatorKet m F (m,x)=F x:=by simp [spectatorKet]
def spectatorApply{ι:Type*}(T:(ι→ℝ)→ₗ[ℝ](ι→ℝ))(F:ℕ×ι→ℝ):ℕ×ι→ℝ:=fun x=>T (fun y=>F (x.1,y)) x.2
lemma actual_pure_aux_action{ι:Type*}(T:(ι→ℝ)→ₗ[ℝ](ι→ℝ))(m:ℕ)(F:ι→ℝ):spectatorApply T (spectatorKet m F)=spectatorKet m (T F):=by
 funext x;rcases x with ⟨n,a⟩
 by_cases h:n=m
 · simp [spectatorApply,spectatorKet,h]
 · simp [spectatorApply,spectatorKet,h]; change T 0 a = 0; rw [map_zero]; rfl
theorem actual_all_extra_cancel{ι:Type*}(s:Finset ι)(c d e:ι→ℝ):
 (∑i∈s,spectatorMode (c i) (d i) (e i) 2)-2*(∑i∈s,spectatorMode (c i) (d i) (e i) 1)+(∑i∈s,spectatorMode (c i) (d i) (e i) 0)=0:=by
 simp_rw [mul_sum,←sum_sub_distrib,←sum_add_distrib,actual_affine_cancel];simp
lemma no_extra_resonance{Δ Ω U V:ℝ}(hΔ:0<Δ)(hΩ:0<Ω)(hU:Δ≤U)(hV:Δ≤V):
 Δ-U-Ω≠0 ∧ -Δ-U-Ω≠0 ∧ -U-V-Ω≠0:=by
 constructor
 · intro h;linarith
 constructor <;>intro h <;>linarith

def connectedRadial(L Δ:ℝ)(hΔ:3≤Δ)(g:ℝ):ℝ:=∑'n:ℕ,connected Δ (frequency (receiving Δ hΔ n)) g (normOverlap L Δ hΔ n)
lemma ground_omega(Δ:ℝ)(hΔ:3≤Δ):frequency (receiving Δ hΔ 0)=2*Δ-2:=by unfold frequency omega receiving;norm_num <;>ring
lemma connected_factor(Δ:ℝ)(hΔ:3≤Δ):2/(2*Δ-(2*Δ-2))-2/(2*Δ+(2*Δ-2))-8/(2*Δ-2)=1-1/(2*Δ-1)-4/(Δ-1):=by
 rw [show 2*Δ-(2*Δ-2)=2 by ring,show 2*Δ+(2*Δ-2)=2*(2*Δ-1) by ring,show 2*Δ-2=2*(Δ-1) by ring]
 field_simp [show 2*Δ-1≠0 by linarith,show Δ-1≠0 by linarith]
 ring

/-- Exact connected pair coefficient in selected real canonical scalar EFT, after vacuum and one-particle counterterms. -/
theorem actual_connected_radial{L Δ:ℝ}(hL:0<L)(hΔ:3≤Δ)(g:ℝ):
 connectedRadial L Δ hΔ g=g^2*L/(128*π^2*(2*Δ-3))*(1-1/(2*Δ-1)-4/(Δ-1)):=by
 unfold connectedRadial
 rw [tsum_eq_single 0]
 · rw [actual_mode_connected,ground_omega,connected_factor _ hΔ]
   rw [show (g*normOverlap L Δ hΔ 0/2)^2=g^2/4*normOverlap L Δ hΔ 0^2 by ring,normOverlap_sq_ground hL hΔ]
   field_simp [Real.pi_ne_zero,show 2*Δ-3≠0 by linarith,show 2*Δ-1≠0 by linarith,show Δ-1≠0 by linarith] <;>ring
 · intro n hn
   rw [actual_mode_connected,normalized_excited_zero L Δ hΔ n (Nat.pos_of_ne_zero hn)];ring
#print axioms actual_mode_connected
#print axioms actual_affine_cancel
#print axioms actual_all_extra_cancel
#print axioms actual_connected_radial
end AdS5CFT4.Protected.GlobalCubicExchange
