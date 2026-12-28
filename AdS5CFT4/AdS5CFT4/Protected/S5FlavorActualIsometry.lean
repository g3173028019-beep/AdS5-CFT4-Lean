import AdS5CFT4.Protected.S5FlavorPacketGram

/-! The finite-color primitive can carry every true degree-J spherical
harmonic as an operator in the original multi-flavor polynomial
Gaussian. Gram positivity eliminates dependence on the chosen null
source decomposition. This proves an actual linear isometry using the
monic SPO norm, not an abstract equality of ranks. -/
noncomputable section
namespace AdS5CFT4.Protected.S5Packet
open MvPolynomial Finset RoundFive KK.Polarization MixedExchange RoundFive.GeneralMoment
open AdS5CFT4.Protected.SingleParticle (projectedSingle projected_homogeneous)
open scoped Classical ComplexConjugate
variable {E:Type*}[Fintype E]

def colorLin(F:Poly E):(Null→₀ℂ)→ₗ[ℂ]Poly (Axis×E):=Finsupp.linearCombination ℂ (fun v:Null=>weightedLift v.val F)
lemma colorLin_read(F:Poly E)(c:Null→₀ℂ):colorLin F c=colorSum F c:=by
 unfold colorLin colorSum;rw [Finsupp.linearCombination_apply];simp [Finsupp.sum,smul_eq_C_mul]

lemma same_angular_rep(F:Poly E)(j:ℕ)(HF:F.IsHomogeneous j)(c d:Null→₀ℂ)(h:angularSum j c=angularSum j d):colorSum F c=colorSum F d:=by
 have H:angularSum j (c-d)=0:=by
  rw [←angularCombination_read,map_sub]
  change (Finsupp.linearCombination ℂ (pure j) c).val-(Finsupp.linearCombination ℂ (pure j) d).val=0
  rw [angularCombination_read,angularCombination_read,h,sub_self]
 have G:=exact_packet_Gram F F j HF (c-d) (c-d)
 rw [H] at G
 rw [show Gaussian.inner (0:P) (0:P)=0 by simp [Gaussian.inner_coeff],mul_zero] at G
 have E:Gaussian.inner (colorSum F (c-d)) (colorSum F (c-d))=0:=by
  exact (mul_eq_zero.mp G).resolve_left (by exact_mod_cast Nat.factorial_ne_zero j)
 have V:colorSum F (c-d)=0:=(Gaussian.inner_self_zero_iff _).mp E
 rw [←colorLin_read,map_sub,colorLin_read,colorLin_read,sub_eq_zero] at V
 exact V

/-- Choose any decomposition of a true harmonic into complex null
powers; `same_angular_rep` makes the resulting operator independent
of this choice. -/
def rep(k:ℕ)(h:S5Spectral.Harmonic k):Null→₀ℂ:=Classical.choose (represents_all_harmonics k h)
lemma rep_read(k:ℕ)(h:S5Spectral.Harmonic k):angularSum (k+2) (rep k h)=h.val.val:=Classical.choose_spec (represents_all_harmonics k h)

def harmonicLift(F:Poly E)(k:ℕ)(HF:F.IsHomogeneous (k+2)):S5Spectral.Harmonic k→ₗ[ℂ]Poly (Axis×E) where
 toFun H:=colorSum F (rep k H)
 map_add' H G:=by
  rw [←colorLin_read F (rep k H),←colorLin_read F (rep k G),←map_add,colorLin_read]
  apply same_angular_rep F _ HF
  rw [rep_read,←angularCombination_read,map_add]
  change H.val.val+G.val.val=(Finsupp.linearCombination ℂ (pure (k+2)) (rep k H)).val+(Finsupp.linearCombination ℂ (pure (k+2)) (rep k G)).val
  rw [angularCombination_read,angularCombination_read,rep_read,rep_read]
 map_smul' c H:=by
  rw [←colorLin_read F (rep k H),←map_smul,colorLin_read]
  apply same_angular_rep F _ HF
  rw [rep_read,←angularCombination_read,map_smul]
  change c • H.val.val=c • (Finsupp.linearCombination ℂ (pure (k+2)) (rep k H)).val
  rw [angularCombination_read,rep_read]

lemma lift_Gram(F G:Poly E)(k:ℕ)(HF:F.IsHomogeneous (k+2))(HG:G.IsHomogeneous (k+2))(A B:S5Spectral.Harmonic k):
 (((k+2).factorial:ℂ)*harmonicScale (k+2))*Gaussian.inner (harmonicLift F k HF A) (harmonicLift G k HG B)=
 Gaussian.inner F G*(∫s:S,conj (eval (real6 s) A.val.val)*eval (real6 s) B.val.val ∂angular):=by
 have H:=actual_angular_measure F G (k+2) HG (rep k A) (rep k B)
 rw [rep_read,rep_read] at H;exact H

def normScale(F:Poly E)(j:ℕ):ℝ:=Real.sqrt ((j.factorial:ℝ)*harmonicScale j/(Gaussian.inner F F).re)
def normalizedLift(F:Poly E)(k:ℕ)(HF:F.IsHomogeneous (k+2)):S5Spectral.Harmonic k→ₗ[ℂ]Poly (Axis×E):=
 (normScale F (k+2):ℂ) • harmonicLift F k HF

lemma norm_is_real(F:Poly E):((Gaussian.inner F F).re:ℂ)=Gaussian.inner F F:=by
 have H:=AdS5CFT4.Perturbative.BargmannTransport.inner_conj F F
 have E:(Gaussian.inner F F).im=0:=by have h:=congrArg Complex.im H;simp at h;linarith
 apply Complex.ext <;> simp [E]

theorem actual_normal_isometry(F:Poly E)(k:ℕ)(HF:F.IsHomogeneous (k+2))(hF:F≠0)(A B:S5Spectral.Harmonic k):
 Gaussian.inner (normalizedLift F k HF A) (normalizedLift F k HF B)=
 ∫s:S,conj (eval (real6 s) A.val.val)*eval (real6 s) B.val.val ∂angular:=by
 have P:=Gaussian.self_pos _ hF
 have Q:0<harmonicScale (k+2):=by unfold harmonicScale;positivity
 have G:=lift_Gram F F k HF HF A B
 have W:Gaussian.inner F F≠0:=fun e=>hF ((Gaussian.inner_self_zero_iff _).mp e)
 unfold normalizedLift
 simp only [LinearMap.smul_apply,smul_eq_C_mul,WickReal.Frame.inner_scalarL,WickReal.Frame.inner_scalarR,Complex.conj_ofReal]
 rw [←mul_assoc,←pow_two,←Complex.ofReal_pow]
 have X:(normScale F (k+2))^2=( ((k+2).factorial:ℝ)*harmonicScale (k+2))/(Gaussian.inner F F).re:=by unfold normScale;rw [Real.sq_sqrt (by positivity)]
 rw [X]
 push_cast
 rw [norm_is_real]
 calc _=(((k+2).factorial:ℂ)*harmonicScale (k+2)*Gaussian.inner (harmonicLift F k HF A) (harmonicLift F k HF B))/(Gaussian.inner F F):=by ring
      _=_:=by rw [G];field_simp [W]

def actualSPO(N k:ℕ):S5Spectral.Harmonic k→ₗ[ℂ]Poly (Axis×(Fin N×Fin N)):=normalizedLift (projectedSingle N (k+2)) k (projected_homogeneous N (k+2))

theorem finite_rank_harmonic_isometry{N k:ℕ}(hn:k+2≤N)(A B:S5Spectral.Harmonic k):
 Gaussian.inner (actualSPO N k A) (actualSPO N k B)=∫s:S,conj (eval (real6 s) A.val.val)*eval (real6 s) B.val.val ∂angular:=by
 exact actual_normal_isometry _ _ _ (AdS5CFT4.Protected.SingleParticle.projected_single_nonzero hn (by omega)) A B

#print axioms same_angular_rep
#print axioms finite_rank_harmonic_isometry
end AdS5CFT4.Protected.S5Packet
