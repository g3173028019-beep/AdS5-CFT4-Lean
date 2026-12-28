import AdS5CFT4.SUSY.HolomorphicGiantGeometry
import AdS5CFT4.SUSY.SchurGiantHalfSeeds

/-! Selected universal four-real-component κ-fixed seed for
a regular local holomorphic giant in the actual 10d chiral spin
representation. Work with x=c n+s m and oriented tangent triple
(Jm,w,−Jw). Time projection selects the lower two complex AdS
components. The pure-spinor polarization for arbitrary complex
normal makes the κ cancellation independent of the local shape.
This is sufficiency on the regular adapted patch at the stated
AdS center seed, with standard classical flux-free D3 κ input.
It is not global KSE evolution, full brane equations or the
complete supersymmetry of every holomorphic cycle. -/
noncomputable section
open Matrix BigOperators Real
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin.HolomorphicGiant
open SphereSpin

lemma upperV_smul(z:ℂ)(v:Spin6→ℂ):upperV (z • v)=z • upperV v:=rfl
lemma upperV_neg(v:Spin6→ℂ):upperV (-v)= -upperV v:=rfl
lemma τ_pure(x n:SV):τdir x (Jv n) *ᵥ singlet= -(pairSlash x n *ᵥ singlet):=by
 have H:=congrArg (fun w:Spin6→ℂ=>slash x *ᵥ w) (pure_seed n)
 rw [Matrix.mulVec_mulVec,Matrix.mulVec_smul,Matrix.mulVec_mulVec] at H
 have Q:=congrArg upperV H
 unfold seed8 at Q
 simp only [upperV_smul,upper_mulVec_seed] at Q
 have E:pairSlash x (Jv n) *ᵥ singlet=Complex.I • (pairSlash x n *ᵥ singlet):=by
  simpa only [pairSlash] using Q
 rw [τdir,c,upper_smul,Matrix.smul_mulVec,←pairSlash,E,smul_smul,Complex.I_mul_I,neg_one_smul]
lemma pair_JJ(n m:SV)(h:SphereSpin.inner (Jv n) m=0)(h0:SphereSpin.inner n m=0):
 pairSlash (Jv n) (Jv m) *ᵥ singlet= -(pairSlash n m *ᵥ singlet):=by
 have E:(slash (Jv n)*slash (Jv m)) *ᵥ seed8= -( (slash n*slash m) *ᵥ seed8):=by
  rw [←Matrix.mulVec_mulVec,pure_seed m,Matrix.mulVec_smul,Matrix.mulVec_mulVec,
   tangent_anti m (Jv n) (by rw [inner_symm,h]),Matrix.neg_mulVec,←Matrix.mulVec_mulVec,pure_seed n,
   Matrix.mulVec_smul,smul_neg,smul_smul,Complex.I_mul_I,neg_one_smul,neg_neg,
   Matrix.mulVec_mulVec,tangent_anti n m h0,Matrix.neg_mulVec]
 have Q:=congrArg upperV E
 unfold seed8 at Q
 simp only [upperV_neg,upper_mulVec_seed] at Q
 simpa only [pairSlash] using Q
lemma pair_xm(F:Adapted)(c s:ℝ):pairSlash (x F c s) F.m=
 (c:ℂ) • pairSlash F.n F.m+(s:ℂ) • (1:M):=by
 unfold x scalarPos pairSlash
 rw [slash_add,slash_smul,slash_smul,add_mul,smul_mul_assoc,smul_mul_assoc,normal_square F.m (pair_unit F 2)]
 have H(A B:Mat6):upper (A+B)=upper A+upper B:=rfl
 rw [H,upper_smul,upper_smul,upper_one]
def Tp(F:Adapted)(c s:ℝ):M:=τdir (x F c s) (P F)
def Tu(F:Adapted)(c s:ℝ):M:=τdir (x F c s) (U F)
def Tv(F:Adapted)(c s:ℝ):M:=τdir (x F c s) (V F)
def Tw(F:Adapted)(c s:ℝ):M:=τdir (x F c s) (W F)
def triple(F:Adapted)(c s:ℝ):M:=Tu F c s*Tv F c s*Tw F c s
def G(F:Adapted):M:=pairSlash F.n F.m
lemma TvTw(F:Adapted)(c s:ℝ)(h:c^2+s^2=1):Tv F c s*Tw F c s= -(pairSlash F.w (Jv F.w)):=by
 unfold Tv Tw
 rw [gamma_pair _ _ _ (x_unit F c s h) (xV F c s) (xW F c s)]
 unfold V W pairSlash
 rw [←neg_one_smul ℂ (Jv F.w),slash_smul,mul_smul_comm,upper_smul,neg_one_smul]
lemma triple_singlet(F:Adapted)(c s:ℝ)(h:c^2+s^2=1):
 triple F c s *ᵥ singlet=(Complex.I*(s:ℂ)) • singlet+(Complex.I*(c:ℂ)) • (G F *ᵥ singlet):=by
 rw [triple,mul_assoc,TvTw F c s h,←Matrix.mulVec_mulVec,Matrix.neg_mulVec,
  normal_plane F.w (show SphereSpin.inner F.w F.w=1 from pair_unit F 4),Matrix.mulVec_neg,Matrix.mulVec_smul]
 unfold Tu U
 rw [τ_pure,pair_xm,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,Matrix.one_mulVec]
 unfold G
 module
lemma p_triple_singlet(F:Adapted)(c s:ℝ)(h:c^2+s^2=1):
 (Tp F c s*triple F c s) *ᵥ singlet=Complex.I • (G F *ᵥ singlet):=by
 rw [triple,show Tp F c s*(Tu F c s*Tv F c s*Tw F c s)=
  (Tp F c s*Tu F c s)*(Tv F c s*Tw F c s) by noncomm_ring]
 unfold Tp Tu
 rw [gamma_pair _ _ _ (x_unit F c s h) (xP F c s) (xU F c s),
   TvTw F c s h,←Matrix.mulVec_mulVec,Matrix.neg_mulVec,normal_plane F.w (show SphereSpin.inner F.w F.w=1 from pair_unit F 4),
   Matrix.mulVec_neg,Matrix.mulVec_smul]
 unfold P U
 have E:=pair_JJ F.n F.m (pair_ortho F 1 2 (by decide)) (pair_ortho F 0 2 (by decide))
 rw [E,smul_neg,neg_neg,G]

def κ(F:Adapted)(L c s:ℝ):M32:=giantKappa (L/s) c s (Tp F c s) (Tu F c s) (Tv F c s) (Tw F c s)
theorem kappa_block(F:Adapted){L c s:ℝ}(Lp:0<L)(sp:0<s)(h:c^2+s^2=1):
 (κ F L c s).submatrix Sum.inl Sum.inl=
 (1/(s:ℂ)) • ((triple F c s)⊗ₖ gLower 0)+(Complex.I*(c:ℂ)/(s:ℂ)) • sK (Tp F c s*triple F c s):=by
 rw [κ,giant_normalized (div_pos Lp sp) sp h,giantTimeGamma,GALower_odd,add_mul,smul_mul_assoc]
 change (Complex.I/(s:ℂ)) • ((oddA (gLower 0)*oddS (triple F c s)).submatrix Sum.inl Sum.inl+
   (c:ℂ) • (oddS (Tp F c s)*oddS (triple F c s)).submatrix Sum.inl Sum.inl)=_
 rw [AdSodd_Sodd_block,Sodd_Sodd_block]
 simp only [smul_add,smul_smul,sK]
 have E:Complex.I/(s:ℂ)*(-Complex.I)=1/(s:ℂ):=by
  field_simp [show (s:ℂ)≠0 by exact_mod_cast sp.ne']
  rw [pow_two,Complex.I_mul_I,neg_neg]
 rw [E]
 module
def lowerAdS(a:Fin 2→ℂ):V4:=Sum.elim 0 a
lemma lower_eigen(a:Fin 2→ℂ):gLower 0 *ᵥ lowerAdS a=(-Complex.I) • lowerAdS a:=by
 ext j;rcases j with j|j
 · rw [time_upper];simp [lowerAdS]
 · rw [time_lower];simp [lowerAdS,Pi.smul_apply,smul_eq_mul]
def selectedSeed(a:Fin 2→ℂ):V16:=tens singlet (lowerAdS a)
theorem selected_kappa(F:Adapted){L c s:ℝ}(Lp:0<L)(sp:0<s)(h:c^2+s^2=1)(a:Fin 2→ℂ):
 (κ F L c s).submatrix Sum.inl Sum.inl *ᵥ selectedSeed a=selectedSeed a:=by
 rw [kappa_block F Lp sp h,selectedSeed,Matrix.add_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec,
  kron_tensor,sK_tensor,triple_singlet F c s h,p_triple_singlet F c s h,lower_eigen]
 have E(u v w:V4):tens (u+v) w=tens u w+tens v w:=by
  ext i;simp [tens,Pi.add_apply,add_mul]
 rw [E]
 simp only [tensor_smul_left_g,tens_smul_right,smul_add,smul_smul]
 have C:((s:ℂ))≠0:=by exact_mod_cast sp.ne'
 have A:(1/(s:ℂ))*((-Complex.I)*(Complex.I*(s:ℂ)))=1:=by
  field_simp [C];ring_nf;simp [pow_two,Complex.I_mul_I]
 have B:(1/(s:ℂ))*((-Complex.I)*(Complex.I*(c:ℂ)))+
  (Complex.I*(c:ℂ)/(s:ℂ))*Complex.I=0:=by
  field_simp [C];ring
 rw [A,one_smul,add_assoc,←add_smul,B,zero_smul,add_zero]
theorem selected_injective:Function.Injective selectedSeed:=by
 intro a b H
 ext i
 have E:=congrFun H (Sum.inl (0:Fin 2),Sum.inr i)
 simpa [selectedSeed,lowerAdS,tens,singlet,SpatialTwist.basis,SpatialTwist.eSign] using E
theorem local_real_parameters:Module.finrank ℝ (Fin 2→ℂ)=4:=by
 rw [Module.finrank_pi_fintype]
 norm_num [Complex.finrank_real_complex]
#print axioms triple_singlet
#print axioms p_triple_singlet
#print axioms selected_kappa
#print axioms selected_injective
#print axioms local_real_parameters
end AdS5CFT4.SUSY.IIBSpin.HolomorphicGiant
