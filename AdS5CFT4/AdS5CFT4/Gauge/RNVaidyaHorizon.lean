import AdS5CFT4.Gauge.RNVaidyaBalance
import AdS5CFT4.Gauge.VaidyaTrappingHorizon
/-! Outer charged apparent-horizon thermodynamics. The null
expansions and surface gravity use the actual time-dependent
connection. On any differentiable tube of simple positive
outer roots, the local tube area/signature is controlled by the
external charged dust NEC. No event horizon or global existence
claim, no instantaneous thermality of an arbitrary quench. -/
noncomputable section
namespace AdS5CFT4.Gauge.RNVaidya
open Real AdS5CFT4.Moduli.Black AdS5CFT4.Moduli.Charge
open AdS5CFT4.Gauge.Vaidya Ix
open scoped Topology
def outCov(L:ℝ)(m a:Time)(t r:ℝ)(i:Ix):ℝ:=
  sum5 (fun j=>g L m a t r i j*outgoing (f L m a t r) j)
def inCov(L:ℝ)(m a:Time)(t r:ℝ)(i:Ix):ℝ:=
  sum5 (fun j=>g L m a t r i j*incoming j)
theorem out_cov(L:ℝ)(m a:Time)(t r:ℝ)(i:Ix):
    RNVaidya.outCov L m a t r i=match i with | v=> -f L m a t r/2 | Ix.r=>1 | x _=>0:=by
  cases i <;>simp [RNVaidya.outCov,sum5,g,metric,outgoing] <;>ring
theorem in_cov(L:ℝ)(m a:Time)(t r:ℝ)(i:Ix):
    RNVaidya.inCov L m a t r i=if i=v then -1 else 0:=by
  cases i <;>simp [RNVaidya.inCov,sum5,g,metric,incoming]
def covD(L:ℝ)(m a:Time)(N:ℝ→ℝ→Ix→ℝ)(t r:ℝ)(i j:Ix):ℝ:=
  coordD (fun s u=>N s u j) t r i-sum5 (fun k=>realGamma L m a t r k i j*N t r k)
def expansion(L:ℝ)(m a:Time)(N:ℝ→ℝ→Ix→ℝ)(t r:ℝ):ℝ:=
  ∑i:Fin 3,∑j:Fin 3,gi L m a t r (x i) (x j)*RNVaidya.covD L m a N t r (x i) (x j)
theorem screen_out {L t r:ℝ}{m a dm da:Time}(M:HasDerivAt m (dm t) t)(A:HasDerivAt a (da t) t)
    (lp:0<L)(rp:0<r)(i j:Fin 3):
    RNVaidya.covD L m a (RNVaidya.outCov L m a) t r (x i) (x j)=
      if i=j then f L m a t r*r/(2*L^2) else 0:=by
  unfold RNVaidya.covD
  simp_rw [true_gamma M A lp rp,out_cov]
  simp [sum5,coordD,conn,coeff]
  split_ifs <;>ring
theorem screen_in {L t r:ℝ}{m a dm da:Time}(M:HasDerivAt m (dm t) t)(A:HasDerivAt a (da t) t)
    (lp:0<L)(rp:0<r)(i j:Fin 3):
    RNVaidya.covD L m a (RNVaidya.inCov L m a) t r (x i) (x j)=
      if i=j then -r/L^2 else 0:=by
  unfold RNVaidya.covD
  simp_rw [true_gamma M A lp rp,in_cov]
  simp [sum5,coordD,conn,coeff]
theorem actual_expansions {L t r:ℝ}{m a dm da:Time}(M:HasDerivAt m (dm t) t)(A:HasDerivAt a (da t) t)
    (lp:0<L)(rp:0<r):
    RNVaidya.expansion L m a (RNVaidya.outCov L m a) t r=3*f L m a t r/(2*r) ∧
    RNVaidya.expansion L m a (RNVaidya.inCov L m a) t r= -3/r:=by
  unfold RNVaidya.expansion gi
  simp_rw [screen_out M A lp rp,screen_in M A lp rp]
  simp [inverse,ite_mul,mul_ite]
  constructor <;>field_simp [lp.ne',rp.ne'] <;>ring
theorem moving_lapse {L t dm da dH:ℝ}{m a H:Time}(M:HasDerivAt m dm t)(A:HasDerivAt a da t)
    (D:HasDerivAt H dH t)(hp:0<H t):
    HasDerivAt (fun s=>f L m a s (H s)) (fv (a t) dm da (H t)+fr L m a t (H t)*dH) t:=by
  unfold f blackF fv fr jetF
  apply ((((D.pow 2).div_const (L^2)).fun_sub (M.div (D.pow 2) (pow_ne_zero _ hp.ne'))).fun_add
      ((A.pow 2).div ((D.pow 4).const_mul 3) (show 3*(H t)^4≠0 by positivity))).congr_deriv
  simp only [Pi.pow_apply]
  field_simp [hp.ne'];ring
theorem root_mass {L H m a:ℝ}(lp:0<L)(hp:0<H)(root:blackF L m a H=0):
    m=horizonM L H a:=by
  unfold blackF at root
  unfold horizonM
  field_simp [hp.ne',lp.ne'] at root ⊢
  linear_combination -root
theorem root_speed {L t dm da dH:ℝ}{m a H:Time}(M:HasDerivAt m dm t)(A:HasDerivAt a da t)
    (D:HasDerivAt H dH t)(hp:0<H t)(simpRoot:0<fr L m a t (H t))
    (root:∀ᶠ s in 𝓝 t,f L m a s (H s)=0):
    dH= -(fv (a t) dm da (H t))/fr L m a t (H t):=by
  have E:(fun s=>f L m a s (H s))=ᶠ[𝓝 t](fun _=>0):=root
  have J:fv (a t) dm da (H t)+fr L m a t (H t)*dH=0:=by
    rw [←(moving_lapse M A D hp).deriv,E.deriv_eq,deriv_const]
  apply (eq_div_iff simpRoot.ne').2
  linear_combination J
theorem tube_signature {L t dH:ℝ}{m a H:Time}(R:f L m a t (H t)=0):
    AdS5CFT4.Gauge.Vaidya.pair (g L m a t (H t)) (tubeTangent dH) (tubeTangent dH)=2*dH:=by
  simp [g,R,metric,AdS5CFT4.Gauge.Vaidya.pair,sum5,tubeTangent];ring
theorem outer_NEC_signature {L G t dm da dH:ℝ}{m a H:Time}(M:HasDerivAt m dm t)(A:HasDerivAt a da t)
    (D:HasDerivAt H dH t)(gp:0<G)(hp:0<H t)(sp:0<fr L m a t (H t))
    (root:∀ᶠ s in 𝓝 t,f L m a s (H s)=0):
    (∀p:Ix→ℝ,AdS5CFT4.Gauge.Vaidya.pair (g L m a t (H t)) p p=0→0≤AdS5CFT4.Gauge.Vaidya.pair (stress G (a t) dm da (H t)) p p)↔
      0≤AdS5CFT4.Gauge.Vaidya.pair (g L m a t (H t)) (tubeTangent dH) (tubeTangent dH):=by
  rw [tube_signature root.self_of_nhds,root_speed M A D hp sp root,show g L m a t (H t)=metric L (H t) (f L m a t (H t)) by rfl,
    external_NEC gp hp]
  have E: -(fv (a t) dm da (H t))/fr L m a t (H t)=
      (3*dm*(H t)^2-2*a t*da)/(3*(H t)^4*fr L m a t (H t)):=by
    unfold fv
    field_simp [hp.ne',sp.ne'];ring
  rw [E,mul_nonneg_iff_of_pos_left (by norm_num:0<(2:ℝ)),le_div_iff₀ (by positivity:0<3*(H t)^4*fr L m a t (H t)),zero_mul,sub_nonneg]
def entropy(L G r:ℝ):ℝ:=(r/L)^3/(4*G)
theorem outer_local_first_law {L G t dm da dH:ℝ}{m a H:Time}(M:HasDerivAt m dm t)(A:HasDerivAt a da t)
    (D:HasDerivAt H dH t)(lp:0<L)(gp:0<G)(hp:0<H t)(sp:0<fr L m a t (H t))
    (root:∀ᶠ s in 𝓝 t,f L m a s (H s)=0):
    fr L m a t (H t)/(4*Real.pi)*deriv (fun s=>entropy L G (H s)) t=
      power L G (a t) dm da (H t) :=by
  have S:HasDerivAt (fun s=>entropy L G (H s)) (3*(H t)^2*dH/(4*G*L^3)) t:=by
    unfold entropy
    apply (((D.div_const L).pow 3).div_const (4*G)).congr_deriv
    change ((3:ℝ)*(H t/L)^2*(dH/L))/(4*G)=_
    rw [div_pow]
    field_simp [lp.ne',gp.ne']
  rw [S.deriv,root_speed M A D hp sp root,true_power lp gp hp]
  unfold fv injectedEnergy injectedCharge
  field_simp [lp.ne',gp.ne',hp.ne',sp.ne',Real.pi_ne_zero];ring
#print axioms actual_expansions
#print axioms outer_NEC_signature
#print axioms outer_local_first_law
end AdS5CFT4.Gauge.RNVaidya
