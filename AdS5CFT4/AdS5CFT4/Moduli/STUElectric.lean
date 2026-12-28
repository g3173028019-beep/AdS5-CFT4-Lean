import AdS5CFT4.Moduli.STUParameters
/-! True electric connection for three independently charged STU
Cartesian channels. The actual one-form potential vanishes at the
chosen horizon, its derivative and full metric-raised radial flux
are explicit. Gauge normalization is the canonical five-dimensional
one; charges from this conserved flux carry 1/(16πG₅). -/
noncomputable section
namespace AdS5CFT4.Moduli.STU
open Real Filter Set
open scoped Topology BigOperators
def A0(Q:Charge)(M L h:ℝ)(i:Fin 3)(r:ℝ):ℝ:=
  sqrt (M*Q i)/L*(w Q h i-w Q r i)
def ED(Q:Charge)(M L r:ℝ)(i:Fin 3):ℝ:=2*r*sqrt (M*Q i)*w Q r i^2/L
theorem true_Ajet {Q:Charge}{r:ℝ}(rp:0<r)(qp:∀i,0≤Q i)(M L h:ℝ)(i:Fin 3):
    HasDerivAt (A0 Q M L h i) (ED Q M L r i) r:=by
  apply (((w_jet rp qp i).const_sub (w Q h i)).const_mul (sqrt (M*Q i)/L)).congr_deriv
  unfold ED;ring
theorem horizon_gauge(Q:Charge)(M L h:ℝ)(i:Fin 3):A0 Q M L h i h=0:=by unfold A0;ring
def electricF(E:ℝ):Ix→Ix→ℝ
  | .r,.t=>E
  | .t,.r=> -E
  | _,_=>0
def actualF(φ:ℝ→ℝ)(r:ℝ)(i j:Ix):ℝ:=
  coordD i (fun z=>if j=.t then φ z else 0) r-
  coordD j (fun z=>if i=.t then φ z else 0) r
theorem true_electricF {φ:ℝ→ℝ}{r E:ℝ}(d:HasDerivAt φ E r)(i j:Ix):
    actualF φ r i j=electricF E i j:=by
  cases i <;>cases j <;>simp [actualF,coordD,electricF,d.deriv]
def raised(U V W E:ℝ)(i j:Ix):ℝ:=sum5 (fun k=>sum5 (fun l=>inverse U V W i k*inverse U V W j l*electricF E k l))
theorem actual_raised(U V W E:ℝ)(i j:Ix):
    raised U V W E i j= -exp (-2*(U+V))*electricF E i j:=by
  have a:exp (-2*U)*exp (-2*V)=exp (-2*(U+V)):=by rw [←exp_add];congr 1;ring
  cases i <;>cases j <;>simp [raised,sum5,inverse,electricF,ite_mul,mul_ite]
  all_goals ring_nf
  all_goals ring_nf at a
  all_goals left
  all_goals rw [←exp_add] <;> congr 1 <;> ring
def volume(U V W:ℝ):ℝ:=exp (U+V+3*W)
theorem volume_squared(U V W:ℝ):
    volume U V W^2=exp (2*U)*exp (2*V)*exp (2*W)^3:=by
  unfold volume
  rw [←exp_nat_mul,←exp_nat_mul,←exp_add,←exp_add];congr 1;norm_num;ring
def radialFlux(Q:Charge)(M L r:ℝ)(i:Fin 3):ℝ:=
  volume (U Q M L r) (V Q M L r) (W Q L r)*
    exp (-2*lX Q i r)*raised (U Q M L r) (V Q M L r) (W Q L r) (ED Q M L r i) .r .t
theorem flux_factor {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    exp (-U Q M L r-V Q M L r+3*W Q L r-2*lX Q i r)=(B Q r i)^2/(r*L^3):=by
  unfold U V W lX
  rw [show -(log (D Q M r)/2-log L-log (P Q r)/3)-
      (-log (D Q M r)/2+log L+log r+log (P Q r)/6)+3*(log (P Q r)/6-log L)-
      2*(log (P Q r)/3-log (B Q r i))=
        2*log (B Q r i)-(log r+3*log L) by ring,exp_sub,exp_add]
  have b:exp (2*log (B Q r i))=B Q r i^2:=by rw [two_mul,exp_add,exp_log (Bpos rp qp i),pow_two]
  have l:exp (3*log L)=L^3:=by
    calc
      _=exp (log L)^3:=by rw [←exp_nat_mul];norm_num
      _=_:=by rw [exp_log lp]
  rw [b,l,exp_log rp]
theorem physical_flux {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    radialFlux Q M L r i= -2*sqrt (M*Q i)/L^4:=by
  unfold radialFlux volume
  rw [actual_raised,electricF]
  have e:exp (U Q M L r+V Q M L r+3*W Q L r)*exp (-2*lX Q i r)*(-exp (-2*(U Q M L r+V Q M L r)))=
      -exp (-U Q M L r-V Q M L r+3*W Q L r-2*lX Q i r):=by
    rw [mul_neg,←exp_add,←exp_add];congr 2;ring
  rw [←mul_assoc,e,flux_factor lp rp qp i]
  unfold ED w
  field_simp [lp.ne',rp.ne',(Bpos rp qp i).ne'] <;>ring
theorem Maxwell_flux_constant {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(i:Fin 3):
    deriv (fun z=>radialFlux Q M L z i) r=0:=by
  have eq:(fun z=>radialFlux Q M L z i)=ᶠ[𝓝 r](fun _=>-2*sqrt (M*Q i)/L^4):=
    (eventually_gt_nhds rp).mono (fun z zp=>physical_flux lp zp qp i)
  rw [eq.deriv_eq,deriv_const]
def eScaled(Q:Charge)(M L r:ℝ)(i:Fin 3):ℝ:= exp (-2*lX Q i r-2*U Q M L r)*ED Q M L r i^2
def pScaled(Q:Charge)(M L r:ℝ)(i:Fin 3):ℝ:=exp (-lX Q i r+2*V Q M L r)/L^2
theorem electric_factor {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(i:Fin 3):
    exp (-2*lX Q i r-2*U Q M L r)=L^2*B Q r i^2/D Q M r:=by
  unfold lX U
  rw [show -2*(log (P Q r)/3-log (B Q r i))-2*(log (D Q M r)/2-log L-log (P Q r)/3)=
    2*log L+2*log (B Q r i)-log (D Q M r) by ring,exp_sub,exp_add,two_mul,two_mul,
    exp_add,exp_add,exp_log lp,exp_log (Bpos rp qp i),exp_log dp,pow_two,pow_two]
theorem measured_eScaled {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(mp:0≤M)(i:Fin 3):
    eScaled Q M L r i=4*M*r^2/D Q M r*(Q i*w Q r i^2):=by
  unfold eScaled
  rw [electric_factor lp rp qp dp i]
  unfold ED w
  rw [div_pow,mul_pow,mul_pow,mul_pow,sq_sqrt (mul_nonneg mp (qp i))]
  field_simp [lp.ne',dp.ne',(Bpos rp qp i).ne'] <;>ring
theorem measured_pScaled {Q:Charge}{L M r:ℝ}(lp:0<L)(rp:0<r)(qp:∀i,0≤Q i)(dp:0<D Q M r)(i:Fin 3):
    pScaled Q M L r i=r^2*B Q r i/D Q M r:=by
  unfold pScaled lX V
  rw [show -(log (P Q r)/3-log (B Q r i))+2*(-log (D Q M r)/2+log L+log r+log (P Q r)/6)=
    log (B Q r i)+2*log L+2*log r-log (D Q M r) by ring,exp_sub,exp_add,exp_add,two_mul,two_mul,
    exp_add,exp_add,exp_log (Bpos rp qp i),exp_log lp,exp_log rp,exp_log dp]
  field_simp [lp.ne',dp.ne'] <;>ring
#print axioms true_Ajet
#print axioms actual_raised
#print axioms physical_flux
#print axioms Maxwell_flux_constant
#print axioms measured_eScaled
#print axioms measured_pScaled
end AdS5CFT4.Moduli.STU
