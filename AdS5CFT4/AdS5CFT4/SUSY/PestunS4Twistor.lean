import AdS5CFT4.SUSY.PestunS4Connection

/-! Pestun's actual north stereographic conformal Killing spinor
pair (0712.2824 Appendix B.5–B.6). True coordinate derivatives,
actual spin connection and the two coupled equations. The 4d
Euclidean spinor data are complexified ten-dimensional Weyl
parameters, not Lorentzian real MW doublets. The extra conditions
selecting the localization Q are not automatically inferred. -/
noncomputable section
open Matrix BigOperators
namespace AdS5CFT4.SUSY.PestunS4
open IIBSpin
abbrev V32:=IIBSpin.S32→ℂ

lemma xslash_path(x:X4)(μ:Fin 4)(t:ℝ):
 xslash (path x μ t)=xslash x+(t:ℂ) • gam μ:=by
 unfold xslash path
 push_cast
 simp [add_smul,Finset.sum_add_distrib,ite_smul,eq_comm]

def rawWave(x:X4)(s c:V32):V32:=s+xslash x *ᵥ c
def wave(r:ℝ)(x:X4)(s c:V32):V32:=rootOmega r x • rawWave x s c
def tilde(r:ℝ)(x:X4)(s c:V32):V32:=rootOmega r x • (c-(1/(4*r^2):ℝ) • (xslash x *ᵥ s))
def waveJet(r:ℝ)(x:X4)(s c:V32)(μ:Fin 4):V32:=
 (logJet r x μ*rootOmega r x/2) • rawWave x s c+rootOmega r x • (gam μ *ᵥ c)

lemma raw_deriv(x:X4)(s c:V32)(μ:Fin 4):
 HasDerivAt (fun t=>rawWave (path x μ t) s c) (gam μ *ᵥ c) 0:=by
 have H:=((hasDerivAt_id' (0:ℝ)).smul_const (gam μ *ᵥ c)).const_add (rawWave x s c)
 convert H using 1
 · funext t
   rw [rawWave,xslash_path,Matrix.add_mulVec,Matrix.smul_mulVec]
   change s+(xslash x *ᵥ c+(t:ℂ) • (gam μ *ᵥ c))=
     (s+xslash x *ᵥ c)+t • (gam μ *ᵥ c)
   rw [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
   abel
 · exact (one_smul ℝ (gam μ *ᵥ c)).symm

lemma generic_wave_deriv{V:Type*}[NormedAddCommGroup V][NormedSpace ℝ V]
 (f:ℝ→ℝ)(g:ℝ→V)(a:ℝ)(b:V)
 (hf:HasDerivAt f a 0)(hg:HasDerivAt g b 0):
 HasDerivAt (fun t=>f t • g t) (a • g 0+f 0 • b) 0:=by
 convert hf.smul hg using 1
 all_goals first | rfl | (funext t;rfl) | rw [add_comm]

theorem actual_wave_deriv(r:ℝ)(x:X4)(s c:V32)(μ:Fin 4):
 HasDerivAt (fun t=>wave r (path x μ t) s c) (waveJet r x s c μ) 0:=by
 have H:=generic_wave_deriv (fun t=>rootOmega r (path x μ t))
  (fun t=>rawWave (path x μ t) s c) _ _ (root_deriv r x μ) (raw_deriv x s c μ)
 rw [path_zero] at H
 exact H

section Generic
variable {I:Type*}[Fintype I][DecidableEq I]
lemma twistor_algebra(G X:Matrix I I ℂ)(s c:I→ℂ)(o w a p n:ℂ)
 (sq:X*X=n • (1:Matrix I I ℂ))(weight:o*(1+a*n)=1):
 (-(o*a*p*w)) • (s+X *ᵥ c)+w • (G *ᵥ c)+
 (-(o*a) • (G*X-p • (1:Matrix I I ℂ))) *ᵥ (w • (s+X *ᵥ c))=
 o • (G *ᵥ (w • (c-a • (X *ᵥ s)))):=by
 have H:w-o*a*w*n=o*w:=by linear_combination -w*weight
 have XX:X *ᵥ (X *ᵥ c)=n • c:=by rw [Matrix.mulVec_mulVec,sq,Matrix.smul_mulVec,Matrix.one_mulVec]
 calc
  _=(w-o*a*w*n) • (G *ᵥ c)-(o*a*w) • (G *ᵥ (X *ᵥ s)):=by
    simp only [Matrix.smul_mulVec,Matrix.mulVec_smul,Matrix.sub_mulVec,Matrix.add_mulVec,
       Matrix.one_mulVec,←Matrix.mulVec_mulVec,Matrix.mulVec_add,smul_add,smul_sub,smul_smul,XX]
    module
  _=_:=by rw [H];simp only [Matrix.mulVec_smul,Matrix.mulVec_sub,smul_sub,smul_smul];module
end Generic

lemma omega_weight{r:ℝ}(hr:0<r)(x:X4):omega r x*(1+(1/(4*r^2))*sqNorm x)=1:=by
 have H:=omega_id hr x
 field_simp [hr.ne']
 linear_combination H

theorem twistor_equation{r:ℝ}(hr:0<r)(x:X4)(s c:V32)(μ:Fin 4):
 waveJet r x s c μ+spinConn r x μ *ᵥ wave r x s c=
 omega r x • (gam μ *ᵥ tilde r x s c):=by
 have H:=twistor_algebra (gam μ) (xslash x) s c (omega r x:ℂ) (rootOmega r x:ℂ)
    ((1/(4*r^2):ℝ):ℂ) (x μ:ℂ) (sqNorm x:ℂ) (xslash_sq x)
    (by exact_mod_cast omega_weight hr x)
 have E:logJet r x μ*rootOmega r x/2=
   -(omega r x*(1/(4*r^2))*x μ*rootOmega r x):=by unfold logJet;ring
 rw [actual_spin_connection,waveJet,E]
 unfold wave tilde rawWave
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ)]
 push_cast at H ⊢
 simp only [div_eq_mul_inv,one_mul,mul_assoc] at H ⊢
 exact H

lemma tilde_is_wave(r:ℝ)(x:X4)(s c:V32):
 tilde r x s c=wave r x c ((-1/(4*r^2):ℝ) • s):=by
 unfold tilde wave rawWave
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.mulVec_smul,sub_eq_add_neg]
 push_cast
 simp [neg_div,neg_smul]

lemma tilde_twice(r:ℝ)(x:X4)(s c:V32):
 tilde r x c ((-1/(4*r^2):ℝ) • s)=(-1/(4*r^2):ℝ) • wave r x s c:=by
 unfold tilde wave rawWave
 simp only [Matrix.mulVec_smul,smul_add,smul_sub,smul_smul]
 module

theorem second_equation{r:ℝ}(hr:0<r)(x:X4)(s c:V32)(μ:Fin 4):
 waveJet r x c ((-1/(4*r^2):ℝ) • s) μ+spinConn r x μ *ᵥ tilde r x s c=
 (-omega r x/(4*r^2):ℝ) • (gam μ *ᵥ wave r x s c):=by
 rw [tilde_is_wave,twistor_equation hr,tilde_twice]
 simp only [RCLike.real_smul_eq_coe_smul (K:=ℂ),Matrix.mulVec_smul,smul_smul]
 push_cast
 apply congrArg (fun z:ℂ=>z • (gam μ *ᵥ wave r x s c))
 ring

theorem actual_tilde_deriv(r:ℝ)(x:X4)(s c:V32)(μ:Fin 4):
 HasDerivAt (fun t=>tilde r (path x μ t) s c) (waveJet r x c ((-1/(4*r^2):ℝ) • s) μ) 0:=by
 simp_rw [tilde_is_wave]
 exact actual_wave_deriv _ _ _ _ _

#print axioms actual_wave_deriv
#print axioms twistor_equation
#print axioms second_equation
#print axioms actual_tilde_deriv
end AdS5CFT4.SUSY.PestunS4
