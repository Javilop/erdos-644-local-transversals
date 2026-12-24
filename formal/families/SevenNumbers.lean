import SevenRows

namespace Seven
variable {k x y z h c a p q i j o l e g h' c' a' g' e' u v : Nat}

def offset (k x : Nat) : Int := 87*(x:Int)-31*k
def width (k x y z : Nat) : Int := 87*((x:Int)+y-z)-45*k
def residue (k x h a : Nat) : Int := 87*((k:Int)-x-h-a)

structure Tight (k x y z h a p o : Nat) : Prop where
  range : 0 < width k x y z ∧ width k x y z < offset k y ∧ offset k y ≤ offset k x
  short : 15*offset k x < 53*(k:Int)
  tilt : 3*(offset k x-2*offset k y) < 5*(k:Int)
  alt : 3*(k:Int) < offset k x → (k:Int) ≤ offset k y ∨
    residue k x h a < 7*offset k y-offset k x-3*k-4*width k x y z
  long : 58*k < 87*(p+o)

set_option maxHeartbeats 1500000 in
theorem tighten (d : Data k x y z h c a p q i j o l) : Tight k x y z h a p o := by
  obtain ⟨xy,hi,zlo,zhi,hc,xc,chi,total,av,eq,xp,phi,qhi,qo,ov',ji,one,two,three⟩ := d
  let X := offset k x
  let Y := offset k y
  let w := width k x y z
  let R := residue k x h a
  have hw : 0 < w ∧ w < Y ∧ Y ≤ X := by unfold w X Y width offset; omega
  have hr : 2*X+Y ≤ 8*(k:Int) := by unfold X Y offset; omega
  have nr : 0 ≤ R := by unfold R residue; omega
  have ll : 87*l+31*k ≤ 87*y := by omega
  have qa : 87*q+87*x < 56*k+87*l := by omega
  have hab : 3*(k:Int)+w < 3*Y ∨ X+3*k+4*w+R < 7*Y ∨ 3*X < 5*k+3*Y-3*w := by
    rcases three with A|B
    · left
      unfold w Y width offset
      grind
    · right
      by_cases zero : l = 0
      · right
        unfold X Y w offset width
        grind
      · left
        unfold X Y w R offset width residue
        grind
  obtain ⟨short,tilt,alt⟩ := offsets k X Y w R ⟨hw.1,hw.2.1⟩ nr hr hab
  exact ⟨hw,short,tilt,alt,by grind⟩

structure FirstCount (k x y z h c a g e : Nat) : Prop where
  all : h+c+a+e=k
  cut : 87*g+87*x ≤ 14*k+87*z
  cle : x ≤ c
  cmax : 87*(c+x+y) ≤ 101*k
  hcut : 87*h+45*k < 87*(y+c)

def allowance (k x y : Nat) := 3*k+87*y-87*x

set_option maxHeartbeats 1600000 in
theorem prepare (d : Data k x y z h c a p q i j o l) (t : Tight k x y z h a p o)
    (b : FirstCount k x y z h c a g e) (b' : FirstCount k y x z h' c' a' g' e')
    (lu : u+y+z=k) (lv : v+x+z=k) :
    87*h' ≤ 25*k ∧ 87*h ≤ 25*k ∧ 87*q ≤ 25*k ∧
    Ready k x y z u v g g' (allowance k x y) ∧ Ready k y x z v u g' g (3*k) ∧
    Ready k y x z v u g' j 0 := by
  obtain ⟨xy,hi,zlo,zhi,hc,xc,chi,_,_,eq,_,phi,qhi,_,_,ji,_,_,_⟩ := d
  have gg := b.cut
  have gg' := b'.cut
  have cc' := b'.cmax
  have hh' := b'.hcut
  have tilt := t.tilt
  have short := t.short
  unfold offset at tilt short
  have ve : 87*x ≤ 3*k+87*y := by omega
  have ll : 87*l+31*k ≤ 87*y := by omega
  unfold allowance
  refine ⟨by grind,by grind,by grind,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_,?_,?_⟩⟩
  all_goals grind

end Seven
