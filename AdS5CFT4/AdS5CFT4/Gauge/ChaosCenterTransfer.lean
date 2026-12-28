import AdS5CFT4.Gauge.ChaosShootUV
import AdS5CFT4.Gauge.ChaosStarPoleZero
/-! # Reconstructed ordinary scalar transfer of the true resolved center
At e=0 the original KS system can be expressed in (Y,Y′) coordinates.
All parameter r dependence disappears from its ordinary scalar equation.
We transport actual Wronskians; no equality of unrelated shoots is assumed.
-/
noncomputable section
namespace AdS5CFT4.Gauge.Chaos.Detune.Code
open Complex Real Set Filter MeasureTheory Rad Euler
open AdS5CFT4.Gauge.BulkSound (f)
open scoped Topology
abbrev CPair : Type := ℂ × ℂ
def S0 (r u:ℂ):=(r+1/4)*u-1/(2*(1+u))
def S1 (r u:ℂ):=(r+1/4)+1/(2*(1+u)^2)
theorem center_coeff (r u:ℂ):
    A 0 r u= -f u*S0 r u ∧ B 0 u=(f u)^2 ∧
    C 0 r u= -(S0 r u)^2 ∧ D 0 r u=(1+u^2)/u+f u*S0 r u:=by
  refine ⟨?_,?_,?_,?_⟩ <;>norm_num [A,B,C,D,G,S,sig,tau,lam,S0] <;>ring <;>simp
attribute [local irreducible] Star.wave Star.waveD Star.profile
def liftC (r:ℂ) (u:ℝ) (W:CPair):CPair:=(W.1,-S0 r (u:ℂ)*W.1+f (u:ℂ)*W.2)
def ordinarySlope (u:ℂ) (W:CPair):CPair:=(W.2,(W.2-Star.V u*W.1)/u)
def ordinary (W:ℝ→CPair) (I:Set ℝ):Prop:=∀u∈I,HasDerivAt W (ordinarySlope u (W u)) u
private theorem dfst {F:ℝ→CPair} {v:CPair} {x:ℝ} (h:HasDerivAt F v x):HasDerivAt (fun t=>(F t).1) v.1 x:=by simpa using h.hasFDerivAt.fst.hasDerivAt
private theorem dsnd {F:ℝ→CPair} {v:CPair} {x:ℝ} (h:HasDerivAt F v x):HasDerivAt (fun t=>(F t).2) v.2 x:=by simpa using h.hasFDerivAt.snd.hasDerivAt
theorem scalar_center {W:ℝ→CPair} {r:ℂ} {a b:ℝ} (H:physical (0,r) W (Ioo a b)) (a0:0≤a) (b1:b≤1):
    ordinary (fun u=>liftC r u (W u)) (Ioo a b):=by
  intro u h;have z:0<u:=a0.trans_lt h.1;have h1:u<1:=h.2.trans_le b1
  have U:HasDerivAt (fun x:ℝ=>(x:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  have n:(u:ℂ)≠0:=ofReal_ne_zero.mpr z.ne'
  have p:1+(u:ℂ)≠0:=by exact_mod_cast (show 1+u≠0 by positivity)
  have f0:f (u:ℂ)≠0:=by unfold f;exact_mod_cast (show 1-u^2≠0 by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+u by positivity)])
  have ds:HasDerivAt (fun t:ℝ=> S0 r t) (S1 r u) u:=by
    have a:HasDerivAt (fun t:ℝ=>1/(2*(1+(t:ℂ)))) _ u:=(hasDerivAt_const u (1:ℂ)).fun_div ((U.const_add 1).const_mul 2) (mul_ne_zero (by norm_num) p)
    apply ((U.const_mul (r+1/4)).sub a).congr_deriv;unfold S1;field_simp [p] <;>ring
  have df:HasDerivAt (fun t:ℝ=>f t) (-2*(u:ℂ)) u:=by
    apply ((U.pow 2).const_sub 1).congr_deriv;norm_num <;>ring
  have hd:=H u h
  have d1:=dfst hd;have d2:=dsnd hd
  obtain ⟨aa,bb,cc,dd⟩:=center_coeff r (u:ℂ)
  have dY:HasDerivAt (fun t=>(W t).1) ((liftC r u (W u)).2) u:=by
    apply d1.congr_deriv;change _=_;unfold slope liftC;rw [aa,bb];field_simp [f0] <;>ring
  apply (d1.prodMk ((ds.neg.mul d1).add (df.mul d2))).congr_deriv
  ext1
  · change _=_;exact d1.unique dY
  · change _=_;unfold slope ordinarySlope liftC;rw [aa,bb,cc,dd]
    have nf:1-(u:ℂ)^2≠0:=f0
    simp only [Pi.neg_apply]
    unfold S0 S1 Star.V f;field_simp [n,p,nf] <;>ring
set_option maxHeartbeats 400000 in
theorem lift_cont {W:ℝ→CPair} (r:ℂ) {a b:ℝ} (a0:0≤a) (H:ContinuousOn W (Icc a b)):
    ContinuousOn (fun u=>liftC r u (W u)) (Icc a b):=by
  have U:ContinuousOn (fun x:ℝ=>(x:ℂ)) (Icc a b):=Complex.continuous_ofReal.continuousOn
  have P:ContinuousOn (fun u:ℝ=>2*(1+(u:ℂ))) (Icc a b):=(continuousOn_const.mul (continuousOn_const.add U))
  have nn(x:ℝ) (hx:x∈Icc a b):2*(1+(x:ℂ))≠0:=by
    have p:0≤x:=a0.trans hx.1
    have n:1+(x:ℂ)≠0:=by exact_mod_cast (show 1+x≠0 by positivity)
    exact mul_ne_zero (by norm_num) n
  have L:ContinuousOn (fun u:ℝ=>S0 r u) (Icc a b):=(continuousOn_const.mul U).sub (continuousOn_const.div P nn)
  have F:ContinuousOn (fun u:ℝ=>f u) (Icc a b):=continuousOn_const.sub (U.pow 2)
  have Y:ContinuousOn (fun x=>(W x).1) (Icc a b):=H.fst
  have Z:ContinuousOn (fun x=>(W x).2) (Icc a b):=H.snd
  unfold liftC
  exact Y.prodMk ((L.neg.mul Y).add (F.mul Z))
def reference (a b:ℂ) (u:ℝ):CPair:=(Star.wave a b u,Star.waveD a b u)
theorem ref_cont (a b:ℂ):Continuous (reference a b):=(Star.wave_con a b).prodMk (Star.waveD_con a b)
theorem ref_ordinary (a b:ℂ):ordinary (reference a b) (Ioo (0:ℝ) 1):=by
  intro u hu
  apply ((Star.wD a b hu.1).prodMk (Star.wDD a b hu)).congr_deriv
  ext1
  · rfl
  · have e:=Star.wave_reduced a b ⟨hu.1,hu.2.le⟩
    change Star.waveDD a b u=(Star.waveD a b u-Star.V u*Star.wave a b u)/(u:ℂ)
    apply (eq_div_iff (ofReal_ne_zero.mpr hu.1.ne')).mpr
    unfold Star.eqn at e;linear_combination -e
def basis0:=reference 1 0
def basis1:=reference 0 1
def Wrat (A B:ℝ→CPair) (u:ℝ):=det (A u) (B u)/(u:ℂ)
theorem ratio_d {A B:ℝ→CPair} {I:Set ℝ} (a:ordinary A I) (b:ordinary B I) {u:ℝ} (h:u∈I) (p:0<u):
    HasDerivAt (Wrat A B) 0 u:=by
  have uD:HasDerivAt (fun t:ℝ=>(t:ℂ)) 1 u:=(hasDerivAt_id' u).ofReal_comp
  have d1:HasDerivAt (fun t=>det (A t) (B t)) _ u:=(((dfst (a u h)).mul (dsnd (b u h))).sub ((dsnd (a u h)).mul (dfst (b u h))))
  apply (d1.div uD (ofReal_ne_zero.mpr p.ne')).congr_deriv
  unfold ordinarySlope det;simp only [Pi.sub_apply,Pi.mul_apply];field_simp [ofReal_ne_zero.mpr p.ne'] <;>ring
theorem ratio_eq {A B:ℝ→CPair} {a b:ℝ} (a0:0≤a) (hA:ordinary A (Ioo a b)) (hB:ordinary B (Ioo a b))
    {x y:ℝ} (hx:x∈Ioo a b) (hy:y∈Ioo a b):Wrat A B x=Wrat A B y:=by
  have step {x y:ℝ} (hx:x∈Ioo a b) (hy:y∈Ioo a b) (le:x≤y):Wrat A B x=Wrat A B y:=by
    have sub:Icc x y⊆Ioo a b:=fun _ h=>⟨hx.1.trans_le h.1,h.2.trans_lt hy.2⟩
    have c:ContinuousOn (Wrat A B) (Icc x y):=fun u hu=>(ratio_d hA hB (sub hu) (a0.trans_lt (sub hu).1)).continuousAt.continuousWithinAt
    have e:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le le c
      (fun u hu=>ratio_d hA hB (sub (Ioo_subset_Icc_self hu)) (a0.trans_lt (sub (Ioo_subset_Icc_self hu)).1)) (intervalIntegrable_const (c:=(0:ℂ)))
    have z:Wrat A B y-Wrat A B x=0:=by simpa using e.symm
    exact (sub_eq_zero.mp z).symm
  rcases le_total x y with le|le
  · exact step hx hy le
  · exact (step hy hx le).symm
theorem basis_det {u:ℝ} (h:u∈Ioc (0:ℝ) 1):
    det (basis0 u) (basis1 u)=2*(Star.profile AdS5CFT4.Gauge.VectorShear.zero)*(u:ℂ):=by
  have e:=Star.wr_transport h;unfold Star.wrRat at e;simp only [ofReal_one,div_one] at e
  rw [Star.horizon_transfer] at e
  unfold basis0 basis1 reference det
  unfold Star.wr at e
  simpa only [Prod.fst,Prod.snd,mul_comm (Star.wave 0 1 u) (Star.waveD 1 0 u)] using (div_eq_iff (ofReal_ne_zero.mpr h.1.ne')).mp e
def sumRef (c d:ℂ) (u:ℝ):CPair:=c•basis0 u+d•basis1 u
theorem sumRef_cont (c d:ℂ):Continuous (sumRef c d):=((ref_cont 1 0).const_smul c).add ((ref_cont 0 1).const_smul d)
private theorem cramer (a b w:CPair) (hn:det a b≠0):
    w=(det w b/det a b)•a+(det a w/det a b)•b:=by
  ext1
  · change w.1=det w b/det a b*a.1+det a w/det a b*b.1;field_simp [hn];unfold det;ring
  · change w.2=det w b/det a b*a.2+det a w/det a b*b.2;field_simp [hn];unfold det;ring
theorem spans {W:ℝ→CPair} {a b:ℝ} (a0:0≤a) (b1:b≤1) (ab:a<b)
    (Hw:ordinary W (Ioo a b)) (Cw:ContinuousOn W (Icc a b)):
    ∃c d:ℂ,EqOn W (sumRef c d) (Icc a b):=by
  let x:ℝ:=(a+b)/2
  have hx:x∈Ioo a b:=⟨by dsimp [x];linarith,by dsimp [x];linarith⟩
  have sub:Ioo a b⊆Ioo (0:ℝ) 1:=fun _ h=>⟨a0.trans_lt h.1,h.2.trans_le b1⟩
  have h0:ordinary basis0 (Ioo a b):=fun t ht=>ref_ordinary 1 0 t (sub ht)
  have h1:ordinary basis1 (Ioo a b):=fun t ht=>ref_ordinary 0 1 t (sub ht)
  let n:ℂ:=2*Star.profile AdS5CFT4.Gauge.VectorShear.zero
  have nn:n≠0:=mul_ne_zero (by norm_num) Star.nonzero_normal
  let c:=Wrat W basis1 x/n
  let d:=Wrat basis0 W x/n
  refine ⟨c,d,?_⟩
  have K:EqOn W (sumRef c d) (Ioo a b):=by
    intro u hu
    have U:(u:ℂ)≠0:=ofReal_ne_zero.mpr (sub hu).1.ne'
    have e:det (basis0 u) (basis1 u)=n*(u:ℂ):=basis_det ⟨(sub hu).1,(sub hu).2.le⟩
    have ne:det (basis0 u) (basis1 u)≠0:=by rw [e];exact mul_ne_zero nn U
    have r1:=ratio_eq a0 Hw h1 hu hx
    have r2:=ratio_eq a0 h0 Hw hu hx
    have C:det (W u) (basis1 u)/det (basis0 u) (basis1 u)=c:=by unfold c;rw [←r1,e];unfold Wrat;field_simp [nn,U] <;>ring
    have D:det (basis0 u) (W u)/det (basis0 u) (basis1 u)=d:=by unfold d;rw [←r2,e];unfold Wrat;field_simp [nn,U] <;>ring
    calc W u=(det (W u) (basis1 u)/det (basis0 u) (basis1 u))•basis0 u+(det (basis0 u) (W u)/det (basis0 u) (basis1 u))•basis1 u:=cramer _ _ _ ne
      _=sumRef c d u:=by rw [C,D];rfl
  have cc:IsClosed {u∈Icc a b|W u=sumRef c d u}:=isClosed_Icc.isClosed_eq Cw (sumRef_cont c d).continuousOn
  have h:=closure_minimal (show Ioo a b⊆{u∈Icc a b|W u=sumRef c d u} from fun u ht=>⟨Ioo_subset_Icc_self ht,K ht⟩) cc
  rw [closure_Ioo ab.ne] at h
  exact fun u hu=>(h hu).2
#print axioms scalar_center
#print axioms spans
end AdS5CFT4.Gauge.Chaos.Detune.Code

