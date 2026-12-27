import ReinasTaylor.EnunciadosFisica
import ReinasTaylor.Primitiva
import ReinasTaylor.Trazas

namespace ReinasTaylor
open Set
theorem cadenaFuerte : LeyCadenaFuerte := by
  intro a b B p
  induction p with
  | zero =>
    intro f h
    exact ⟨fun _ => f,rfl,fun i hi => (Nat.not_lt_zero i hi).elim,(baseSuave h).2.2,fun _ _ => (baseSuave h).2.1⟩
  | succ p ih =>
    intro f h
    obtain ⟨hf,g,hg,hs⟩ := h
    obtain ⟨H,h0,hd,hl,hb⟩ := ih hs
    refine ⟨fun j => Nat.casesOn j f H, rfl, ?_, hl, ?_⟩
    case refine_2 =>
      intro i hi
      cases i with
      | zero => exact hf.2.1
      | succ i => exact hb i (Nat.le_of_succ_le_succ hi)
    intro i hi
    cases i with
    | zero =>
      change Deriva a b f (H 0)
      rwa [h0]
    | succ i => exact hd i (Nat.lt_of_succ_lt_succ hi)

theorem cadena : LeyCadena := by
  intro a b B p f hs
  obtain ⟨H,h0,hd,hl,_⟩ := cadenaFuerte hs
  exact ⟨H,h0,hd,hl⟩

theorem construccion : LeyConstruccion := by
  intro a b B p f hab hs
  obtain ⟨hb,_,hl⟩ := baseSuave hs
  obtain ⟨G,hG,hg⟩ := primitiva hab hb hl
  obtain ⟨H,hH,hd,ht,htop⟩ := cadenaFuerte hs
  refine ⟨fun j => Nat.casesOn j G H, hG, hH, ⟨hb, ?_, ht⟩, ?_⟩
  case refine_2 =>
    intro j hj hh
    cases j with
    | zero => omega
    | succ i => exact htop i (Nat.le_of_succ_le_succ hh)
  intro j hj
  cases j with
  | zero =>
    change Deriva a b G (H 0)
    rwa [hH]
  | succ j => exact hd j hj

theorem regular : LeyRegular := by
  intro a b B p f hab h
  obtain ⟨G,h0,h1,hreg,_⟩ := construccion hab h
  exact ⟨G,h0,h1,hreg⟩

end ReinasTaylor
