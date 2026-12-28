import AdS5CFT4.Protected.Mixed22ppSourceBridge

/-! Convert the actual finite-index tensor contractions and the
independently measured inverse angular metrics to the two usual
R invariants for 22pp, with fixed literal source order.
This comparison tracks σ=(13)(24) and τ=(14)(23) throughout.
It does not infer the extra-dimensional manifold from the R labels. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedQuartic.SourceBridge
open RoundFive Real
open AdS5CFT4.Protected.MixedExchange
open AdS5CFT4.Protected.MixedExchange.AllAngle

def prefI(n:ℕ)(a b c e:RoundFive.Six):ℂ:=scalar a b^2*scalar c e^(n+2)
def sig(a b c e:RoundFive.Six):ℂ:=scalar a c*scalar b e/(scalar a b*scalar c e)
def tau(a b c e:RoundFive.Six):ℂ:=scalar a e*scalar b c/(scalar a b*scalar c e)
def slotMonomial(a b c e:RoundFive.Six):Slot→ℂ
 | .id=>1 | .c=>tau a b c e | .ct=>sig a b c e
 | .s=>sig a b c e*tau a b c e
 | .u=>sig a b c e^2 | .ut=>tau a b c e^2

theorem actual_slots(n:ℕ)(a b c e:RoundFive.Six)(hab:scalar a b≠0)(hce:scalar c e≠0)(i:Slot):
 slots (pure2 a) (pure2 b) (pureP c:RankP ℂ n) (pureP e) i=prefI n a b c e*slotMonomial a b c e i:=by
 have E:∀x y:RoundFive.Six,dot x y=scalar x y:=fun _ _=>rfl
 cases i <;>simp only [slots,slotMonomial,literal_id,literal_c,literal_s,literal_u,E,prefI,sig,tau,scalar_symm e c] <;>
 simp only [pow_succ] <;>field_simp [hab,hce] <;>ring

def scalarDirectProjector(sig tau:ℂ):ℂ:=(sig+tau-1/3)/2
def scalarCrossProjector(p sig tau:ℂ):ℂ:=(sig+(p-1)*sig*tau-(p-1)/(p+1)*sig^2)/p
def vectorDirectProjector(sig tau:ℂ):ℂ:=2*(sig-tau)
def hookProjector(p sig tau:ℂ):ℂ:=p/(p-1)*(sig-sig*tau-(p-2)/(p+2)*sig^2)

theorem direct_scalar_sew{N:ℕ}(hN:0<N)(n:ℕ)(a b c e:RoundFive.Six)(hb:scalar b b=0)(he:scalar e e=0)
 (hab:scalar a b≠0)(hce:scalar c e≠0):
 EqualPair.sewn N n a b c e=
 (4*((n:ℂ)+2)/(N:ℂ)^2)*prefI n a b c e*scalarDirectProjector (sig a b c e) (tau a b c e):=by
 rw [EqualPair.equal_pair_tensor hN n _ _ _ _ hb he]
 unfold prefI scalarDirectProjector sig tau
 simp only [pow_succ]
 field_simp [hab,hce,show (N:ℂ)≠0 by exact_mod_cast hN.ne']

theorem crossed_scalar_sew{N:ℕ}(hN:0<N)(n:ℕ)(a b c e:RoundFive.Six)(hc:scalar c c=0)(he:scalar e e=0)
 (hab:scalar a b≠0)(hce:scalar c e≠0):
 sewn N n a c b e=
 (2*((n:ℂ)+2)^2/(N:ℂ)^2)*prefI n a b c e*scalarCrossProjector ((n:ℂ)+2) (sig a b c e) (tau a b c e):=by
 rw [sewn_read]
 unfold exchangeTensor prefI scalarCrossProjector sig tau
 rw [scalar_symm c b]
 simp only [pow_succ]
 have P:(n:ℂ)+2≠0:=by exact_mod_cast (show n+2≠0 by omega)
 field_simp [hab,hce,P,show (N:ℂ)≠0 by exact_mod_cast hN.ne'];ring

theorem hook_angle(k:ℕ)(a b c e:RoundFive.Six)(hab:scalar a b≠0)(hce:scalar c e≠0):
 hookTensor k a c b e=
 prefI (k+1) a b c e*(sig a b c e-sig a b c e*tau a b c e-((k:ℂ)+1)/((k:ℂ)+5)*sig a b c e^2):=by
 unfold hookTensor prefI sig tau
 rw [scalar_symm e c,scalar_symm b c,scalar_symm e b]
 simp only [pow_succ]
 field_simp [hab,hce]

theorem spin_angle(n:ℕ)(a b c e:RoundFive.Six)(hab:scalar a b≠0)(hce:scalar c e≠0):
 spinTensor n a c b e=prefI n a b c e*sig a b c e^2:=by
 unfold spinTensor prefI sig
 simp only [pow_succ]
 field_simp [hab,hce]

theorem direct_R_angle(n:ℕ)(a b c e:RoundFive.Six)(hab:scalar a b≠0)(hce:scalar c e≠0):
 EqualPairR.rAngular n a b c e=
 ((n:ℂ)+2)*prefI n a b c e*vectorDirectProjector (sig a b c e) (tau a b c e):=by
 rw [EqualPairR.actual_r_angular]
 unfold prefI vectorDirectProjector sig tau
 simp only [pow_succ];field_simp [hab,hce]

/-- Actual full canonical hook projector agrees with the independently
quoted source AF/Uruchurtu angular coefficient after scalar
rescaling (the changed p/(p−1) norm, not a fit to the Ward pole). -/
theorem physical_hook_source{N:ℕ}(hN:0<N)(k:ℕ)(a b c e:RoundFive.Six)(hc:scalar c c=0)(he:scalar e e=0)
 (hab:scalar a b≠0)(hce:scalar c e≠0):
 hookPhysical N k a c b e=
 (((k:ℝ)+3)*((k:ℝ)+2)/Witten.Contact.Four.Unequal.Pair22.Quartic.actionPrefactor N*
 Witten.Contact.Four.Unequal.Pair22.spinExternal (k+1):ℝ)*prefI (k+1) a b c e*
 hookProjector ((k:ℂ)+3) (sig a b c e) (tau a b c e):=by
 rw [actual_hook_physical hN k _ _ _ _ hc he,hook_angle k _ _ _ _ hab hce,
  Witten.Contact.Four.Unequal.Pair22.Quartic.actual_prefactor,Witten.Contact.Four.Unequal.Pair22.spin_external]
 unfold hookProjector Witten.MixedExchange.charge
 push_cast
 have P:(Real.pi:ℂ)≠0:=by exact_mod_cast pi_ne_zero
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have K:(k:ℂ)+2≠0:=by exact_mod_cast (show k+2≠0 by omega)
 have K':2+(k:ℂ)≠0:=by simpa [add_comm] using K
 have L:5+(k:ℂ)≠0:=by exact_mod_cast (show 5+k≠0 by omega)
 field_simp [P,H,K,K',L]
 ring_nf
 field_simp [K',L] <;>ring

-- Comparison of the independent measured cubic-product Gram with
-- the source-rescaled scalar and vector/tensor factors used in
-- fullSource. No choice of normalization from the final Ward formula.
def A(N:ℕ):ℝ:=Witten.Contact.Four.Unequal.Pair22.Quartic.actionPrefactor N
lemma Apos{N:ℕ}(hN:0<N):0<A N:=by
 rw [A,Witten.Contact.Four.Unequal.Pair22.Quartic.actual_prefactor]
 have H:0<(N:ℝ):=by exact_mod_cast hN
 positivity

theorem scalar_s_source{N:ℕ}(hN:0<N)(n:ℕ)(a b c e:RoundFive.Six)(hb:scalar b b=0)(he:scalar e e=0)
 (hab:scalar a b≠0)(hce:scalar c e≠0):
 EqualPair.sewn N n a b c e=
 ((RelativeAction.S222 (A N)*RelativeAction.S2pp (A N) ((n:ℝ)+2)/(32*π^2*((n:ℝ)+1)):ℝ):ℂ)*
 prefI n a b c e*scalarDirectProjector (sig a b c e) (tau a b c e):=by
 rw [direct_scalar_sew hN n _ _ _ _ hb he hab hce,RelativeAction.scalar_equal (Apos hN)]
 unfold A
 rw [Witten.Contact.Four.Unequal.Pair22.Quartic.actual_prefactor]
 push_cast
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have P:(Real.pi:ℂ)≠0:=by exact_mod_cast pi_ne_zero
 have Q:(n:ℂ)+1≠0:=by exact_mod_cast (show n+1≠0 by omega)
 field_simp [H,P,Q];ring

theorem scalar_t_source{N:ℕ}(hN:0<N)(n:ℕ)(a b c e:RoundFive.Six)(hc:scalar c c=0)(he:scalar e e=0)
 (hab:scalar a b≠0)(hce:scalar c e≠0):
 sewn N n a c b e=
 (((RelativeAction.S2pp (A N) ((n:ℝ)+2))^2/(32*π^2*((n:ℝ)+1)^2):ℝ):ℂ)*
 prefI n a b c e*scalarCrossProjector ((n:ℂ)+2) (sig a b c e) (tau a b c e):=by
 rw [crossed_scalar_sew hN n _ _ _ _ hc he hab hce,RelativeAction.scalar_crossed (Apos hN)]
 unfold A
 rw [Witten.Contact.Four.Unequal.Pair22.Quartic.actual_prefactor]
 push_cast
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have P:(Real.pi:ℂ)≠0:=by exact_mod_cast pi_ne_zero
 have Q:(n:ℂ)+1≠0:=by exact_mod_cast (show n+1≠0 by omega)
 field_simp [H,P,Q];ring

theorem physical_spin_source{N:ℕ}(hN:0<N)(n:ℕ)(a b c e:RoundFive.Six)(hc:scalar c c=0)(he:scalar e e=0)
 (hab:scalar a b≠0)(hce:scalar c e≠0):
 spinPhysical N n a c b e=
 ((RelativeAction.T (A N)^2/2*Witten.Contact.Four.Unequal.Pair22.spinExternal n:ℝ):ℂ)*
 prefI n a b c e*sig a b c e^2:=by
 rw [actual_spin_physical hN n _ _ _ _ hc he,spin_angle n _ _ _ _ hab hce,RelativeAction.tensor_equal_crossed (Apos hN),
 Witten.Contact.Four.Unequal.Pair22.spin_external]
 unfold A Witten.MixedExchange.charge
 rw [Witten.Contact.Four.Unequal.Pair22.Quartic.actual_prefactor]
 push_cast
 have H:(N:ℂ)≠0:=by exact_mod_cast hN.ne'
 have P:(Real.pi:ℂ)≠0:=by exact_mod_cast pi_ne_zero
 field_simp [H,P];ring

theorem physical_direct_R_source{N:ℕ}(hN:0<N)(L G:ℝ)(n:ℕ)(a b c e:RoundFive.Six)
 (hab:scalar a b≠0)(hce:scalar c e≠0)
 (h:AdS5CFT4.Protected.KK.RVector.inverseCoupling L G=A N):
 EqualPairR.physicalR L G n a b c e=
 ((RelativeAction.V22 (A N)*RelativeAction.Vpp (A N) ((n:ℝ)+2)*Witten.Contact.Four.Unequal.Pair22.spinExternal n:ℝ):ℂ)*
 prefI n a b c e*vectorDirectProjector (sig a b c e) (tau a b c e):=by
 rw [EqualPairR.physicalR,h,direct_R_angle n _ _ _ _ hab hce,RelativeAction.vector_equal (Apos hN)]
 push_cast;ring
#print axioms scalar_s_source
#print axioms scalar_t_source
#print axioms physical_spin_source
#print axioms physical_direct_R_source
#print axioms actual_slots
#print axioms direct_scalar_sew
#print axioms crossed_scalar_sew
#print axioms hook_angle
#print axioms spin_angle
#print axioms direct_R_angle
#print axioms physical_hook_source
end AdS5CFT4.Protected.MixedQuartic.SourceBridge
