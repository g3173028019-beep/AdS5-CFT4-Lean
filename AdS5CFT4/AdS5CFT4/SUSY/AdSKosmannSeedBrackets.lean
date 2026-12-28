import AdS5CFT4.SUSY.AdSKosmannLorentzAlgebra
/-! The four families below are precisely the measured full-patch
Kosmann seed actions, not abstract matrices assigned to labels.
Their brackets use the Lorentz signature of the true γ matrices. -/
noncomputable section
open Matrix BigOperators Real
namespace AdS5CFT4.SUSY.IIBSpin.Kosmann
abbrev Seed:=V4×V4
def seedP(i:Fin 4)(v:Seed):Seed:=(0,gLower i.castSucc *ᵥ v.1)
def seedK(i:Fin 4)(v:Seed):Seed:=(-(gLower i.castSucc *ᵥ v.2),0)
def seedD(v:Seed):Seed:=((1/2:ℂ) • v.1,(-1/2:ℂ) • v.2)
def seedL(i j:Fin 4)(v:Seed):Seed:=(lorentzSpin i j *ᵥ v.1,lorentzSpin i j *ᵥ v.2)
def seedBracket(F G:Seed→Seed)(v:Seed):Seed:=F (G v)-G (F v)
theorem seed_PP(i j:Fin 4)(v:Seed):seedBracket (seedP i) (seedP j) v=0:=by
 apply Prod.ext <;>simp [seedBracket,seedP]
theorem seed_KK(i j:Fin 4)(v:Seed):seedBracket (seedK i) (seedK j) v=0:=by
 apply Prod.ext <;>simp [seedBracket,seedK]
theorem seed_DP(i:Fin 4)(v:Seed):seedBracket seedD (seedP i) v= -seedP i v:=by
 apply Prod.ext <;>simp [seedBracket,seedP,seedD,Matrix.mulVec_smul] <;>module
theorem seed_DK(i:Fin 4)(v:Seed):seedBracket seedD (seedK i) v=seedK i v:=by
 apply Prod.ext <;>simp [seedBracket,seedK,seedD,Matrix.mulVec_smul,smul_neg] <;>module
theorem seed_DL(i j:Fin 4)(v:Seed):seedBracket seedD (seedL i j) v=0:=by
 apply Prod.ext <;>simp [seedBracket,seedD,seedL,Matrix.mulVec_smul]
theorem seed_PK(i j:Fin 4)(v:Seed):
 seedBracket (seedP i) (seedK j) v=(2*metricDelta i j) • seedD v-(2:ℂ) • seedL i j v:=by
 apply Prod.ext
 · change 0-(-(gLower j.castSucc *ᵥ (gLower i.castSucc *ᵥ v.1)))=
    (2*metricDelta i j) • ((1/2:ℂ) • v.1)-(2:ℂ) • (lorentzSpin i j *ᵥ v.1)
   rw [zero_sub,neg_neg,Matrix.mulVec_mulVec,lower_pair_backward,Matrix.sub_mulVec]
   simp only [Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul]
   module
 · change gLower i.castSucc *ᵥ (-(gLower j.castSucc *ᵥ v.2))-0=
    (2*metricDelta i j) • ((-1/2:ℂ) • v.2)-(2:ℂ) • (lorentzSpin i j *ᵥ v.2)
   rw [sub_zero,Matrix.mulVec_neg,Matrix.mulVec_mulVec,lower_pair_forward,Matrix.add_mulVec]
   simp only [Matrix.smul_mulVec,Matrix.one_mulVec,smul_smul]
   module
lemma lorentz_gamma_vec(i j k:Fin 4)(w:V4):
 lorentzSpin i j *ᵥ (gLower k.castSucc *ᵥ w)-gLower k.castSucc *ᵥ (lorentzSpin i j *ᵥ w)=
  metricDelta j k • (gLower i.castSucc *ᵥ w)-metricDelta i k • (gLower j.castSucc *ᵥ w):=by
 rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,←Matrix.sub_mulVec,lorentz_gamma_bracket,
     Matrix.sub_mulVec,Matrix.smul_mulVec,Matrix.smul_mulVec]
theorem seed_LP(i j k:Fin 4)(v:Seed):
 seedBracket (seedL i j) (seedP k) v=
  metricDelta j k • seedP i v-metricDelta i k • seedP j v:=by
 apply Prod.ext
 · simp [seedBracket,seedL,seedP]
 · exact lorentz_gamma_vec i j k v.1
theorem seed_LK(i j k:Fin 4)(v:Seed):
 seedBracket (seedL i j) (seedK k) v=
  metricDelta j k • seedK i v-metricDelta i k • seedK j v:=by
 apply Prod.ext
 · change lorentzSpin i j *ᵥ (-(gLower k.castSucc *ᵥ v.2))-
      (-(gLower k.castSucc *ᵥ (lorentzSpin i j *ᵥ v.2)))=
      metricDelta j k • (-(gLower i.castSucc *ᵥ v.2))-
      metricDelta i k • (-(gLower j.castSucc *ᵥ v.2))
   rw [Matrix.mulVec_neg,smul_neg,smul_neg]
   calc
    _= -(lorentzSpin i j *ᵥ (gLower k.castSucc *ᵥ v.2)-gLower k.castSucc *ᵥ (lorentzSpin i j *ᵥ v.2)):=by abel
    _=_:=by rw [lorentz_gamma_vec];abel
 · simp [seedBracket,seedL,seedK]
lemma lorentz_lorentz_vec(i j k l:Fin 4)(w:V4):
 lorentzSpin i j *ᵥ (lorentzSpin k l *ᵥ w)-lorentzSpin k l *ᵥ (lorentzSpin i j *ᵥ w)=
  metricDelta j k • (lorentzSpin i l *ᵥ w)-metricDelta i k • (lorentzSpin j l *ᵥ w)-
  metricDelta j l • (lorentzSpin i k *ᵥ w)+metricDelta i l • (lorentzSpin j k *ᵥ w):=by
 rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,←Matrix.sub_mulVec,lorentz_lorentz_bracket]
 simp only [Matrix.add_mulVec,Matrix.sub_mulVec,Matrix.smul_mulVec]
theorem seed_LL(i j k l:Fin 4)(v:Seed):
 seedBracket (seedL i j) (seedL k l) v=
  metricDelta j k • seedL i l v-metricDelta i k • seedL j l v-
  metricDelta j l • seedL i k v+metricDelta i l • seedL j k v:=by
 apply Prod.ext
 · exact lorentz_lorentz_vec i j k l v.1
 · exact lorentz_lorentz_vec i j k l v.2
#print axioms seed_PP
#print axioms seed_KK
#print axioms seed_DP
#print axioms seed_DK
#print axioms seed_DL
#print axioms seed_PK
#print axioms seed_LP
#print axioms seed_LK
#print axioms seed_LL
end AdS5CFT4.SUSY.IIBSpin.Kosmann
