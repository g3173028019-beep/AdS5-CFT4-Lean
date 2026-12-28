import AdS5CFT4.SUSY.LightconeContourShift

/-! # Genuine position-space anomalous-dimension projections of string contact terms
The complete Mellin inversion has the claimed U²logU coefficient for
every polynomial in the two independent Mellin variables. Apply it to
the actual three reduced tree-level curvature completions; the real
collinear functions agree, not just their Taylor polynomial at V=1. -/
open Real MeasureTheory Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.Lightcone
open BetaContour StrongIntegrated Schwinger AdS4CFT3.MellinContactDoubleFourier Hahn

def col (M:Amp)(V y:ℝ):=W 2 2 (log V) y*M 2 (freq y) (-freq y)
def wsum (c:ℂ)(M N:Amp):Amp:=fun p q r↦c*M p q r+N p q r
abbrev Term:=ℂ×ℕ×ℕ
def basisSum:List Term→Amp
  | []=>fun _ _ _↦0
  | (c,i,j)::s=>wsum c (basis i j) (basisSum s)
def Good (M:Amp): Prop:=domain M ∧ (∀V,Integrable (col M V)) ∧
   ∀V:ℝ,0<V→Tendsto (normalized M V) (𝓝[>] 0) (𝓝 (coeffLog M V))

theorem pair_product_int {a b c d:ℝ}(A:0<a)(B:0<b)(C:0<c)(D:0<d)(v:ℝ):
    Integrable (fun y↦phase y v*pair a b y*pair c d y):=by
  let K:=‖(Gamma (c+d):ℂ)‖*(∫t,‖profile c d t‖)
  have h (y:ℝ):‖pair c d y‖≤K:=by rw [pair_ft C D,norm_mul];exact mul_le_mul_of_nonneg_left (Real.norm_fourier_le_integral_norm _ _) (norm_nonneg _)
  apply ((pair_int A B).norm.mul_const K).mono' (Continuous.aestronglyMeasurable
    (((by unfold phase;fun_prop:Continuous (fun y:ℝ↦phase y v)).mul (pair_cont A B)).mul (pair_cont C D)))
  filter_upwards with y;change ‖phase y v*pair a b y*pair c d y‖≤‖pair a b y‖*K;rw [norm_mul,norm_mul,phase_norm,one_mul]
  exact mul_le_mul_of_nonneg_left (h _) (norm_nonneg _)

theorem basis_good (n j:ℕ):Good (basis n j):=by
  refine ⟨base_domain n j,?_,fun _ V↦basis_match n j V⟩;intro V
  cases n with
  | zero=>
    apply (pair_product_int (a:=2) (b:=2) (c:=2) (d:=2+j) (by norm_num) (by norm_num) (by norm_num) (by positivity) (log V)).congr
    filter_upwards with y
    unfold col W basis;simp only [rise,one_mul]
    unfold pair;push_cast
    rw [show (2:ℂ)+j-freq y=(2-freq y)+j by ring,recurrent (z:=2-freq y) (by norm_num [freq])];ring
  | succ n=>
    rw [show col (basis (n+1) j) V=0 by funext y;simp [col,basis,rise_zero]];exact integrable_zero ..

theorem zero_good:Good (fun _ _ _↦0):=by
  refine ⟨zero_domain,fun V↦?_,?_⟩
  · rw [show col (fun _ _ _↦0) V=0 by funext y;simp [col]];exact integrable_zero ..
  intro V v;unfold normalized;simpa only [normalized,invM,input,mul_zero,zero_mul,integral_zero,zero_div,coeffLog] using
    (tendsto_const_nhds (x:=(0:ℂ)) (f:=𝓝[>] (0:ℝ)))

theorem add_good {M N:Amp}(a:Good M)(b:Good N)(c:ℂ):Good (wsum c M N):=by
  have C (V y:ℝ):col (wsum c M N) V y=c*col M V y+col N V y:=by unfold col wsum;ring
  have I (U V:ℝ)(u:0<U)(v:0<V):invM (wsum c M N) U V=c*invM M U V+invM N U V:=by
    let f (m:Amp)(z:ℝ×ℝ):=input m z*powc U (P z.2)*powc V (P z.1-2)
    have eq (z:ℝ×ℝ):f (wsum c M N) z=c*f M z+f N z:=by unfold f wsum input;ring
    unfold invM;change (∫z,f _ z ∂volume.prod volume)=_
    simp_rw [eq];rw [integral_add ((inverse_int a.1 u v).const_mul c) (inverse_int b.1 u v),integral_const_mul]
  refine ⟨linear_domain a.1 b.1 c,fun V↦?_,?_⟩
  · simp_rw [show col (wsum c M N) V=(fun y↦c*col M V y+col N V y) from funext (C V)]
    exact ((a.2.1 V).const_mul c).add (b.2.1 V)
  · intro V v;have D:coeffLog (wsum c M N) V=c*coeffLog M V+coeffLog N V:=by
      unfold coeffLog;change _*(∫y,col (wsum c M N) V y)=_;simp_rw [C]
      rw [integral_add ((a.2.1 V).const_mul c) (b.2.1 V),integral_const_mul];unfold col;ring
    rw [D];apply (((a.2.2 V v).const_mul c).add (b.2.2 V v)).congr'
    filter_upwards [self_mem_nhdsWithin] with U u
    unfold normalized;rw [I U V u v];ring

theorem poly_good (s:List Term):Good (basisSum s):=by
  induction s with
  | nil=>exact zero_good
  | cons t s ih=>exact add_good (basis_good t.2.1 t.2.2) ih t.1

theorem shell_match {M:Amp}{s:List Term}(eq:∀p q:ℂ,M p q (2-p-q)=basisSum s p q (2-p-q))
    {V:ℝ}(v:0<V):Tendsto (normalized M V) (𝓝[>] 0) (𝓝 (coeffLog M V)):=by
  have J(y:ℝ):M 2 (freq y) (-freq y)=basisSum s 2 (freq y) (-freq y):=by simpa using eq 2 (freq y)
  have I (z:ℝ×ℝ):input M z=input (basisSum s) z:=by
    have h:P (-(z.2+z.1))=2-P z.2-P z.1:=by linear_combination constraint z.2 z.1
    unfold input;rw [h,eq]
  have K:normalized M V=normalized (basisSum s) V:=by funext U;unfold normalized invM;simp_rw [I]
  rw [K,show coeffLog M V=coeffLog (basisSum s) V by unfold coeffLog;simp_rw [J]]
  exact (poly_good s).2.2 V v

def string0:List Term:=[(1,0,0)]
def string2:List Term:=[(8,2,0),(8,1,1),(-40,1,0),(8,0,2),(-40,0,1),(45,0,0)]
def string3:List Term:=[(8,2,1),(-18,2,0),(8,1,2),(-66,1,1),(90,1,0),(-18,0,2),(90,0,1),(-80,0,0)]

theorem physical_contacts {V:ℝ}(v:0<V)(h:V≤1):
    Tendsto (normalized M0 V) (𝓝[>] 0) (𝓝 (-(9/35:ℂ)*(block0 (1-V):ℝ))) ∧
    Tendsto (normalized M2 V) (𝓝[>] 0) (𝓝 (-(17/7:ℂ)*(block0 (1-V):ℝ)-(320/693:ℂ)*(block2 (1-V):ℝ))) ∧
    Tendsto (normalized M3 V) (𝓝[>] 0) (𝓝 ((80/77:ℂ)*(block2 (1-V):ℝ))) :=by
  rw [←splitR v h,←splitD4 v h,←splitD6 v h]
  refine ⟨shell_match (s:=string0) ?_ v,shell_match (s:=string2) ?_ v,shell_match (s:=string3) ?_ v⟩
  all_goals intro p q;simp [M0,M2,M3,quadratic,cubic,string0,string2,string3,basisSum,wsum,basis,rise] <;>ring

#print axioms shell_match
#print axioms physical_contacts
end AdS5CFT4.SUSY.Lightcone
