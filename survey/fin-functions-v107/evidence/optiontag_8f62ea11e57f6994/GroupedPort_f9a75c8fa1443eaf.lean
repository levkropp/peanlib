import Replay
import FinTableBase
import FinTableSupport
import OptionNAryExact
import Mathlib.Data.Option.NAry
namespace Peanlib.FinFunctionExact
set_option maxHeartbeats 10000000
set_option linter.unusedVariables false
set_option linter.deprecated false
theorem exact_964cb0e4ba88 : type_of% @Option.map₂_def := by
  intro α β γ f a b
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2Def certificate f a b

theorem exact_40382e00cc66 : type_of% @Option.map₂_some_some := by
  intro α β γ f a b
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2Some certificate f a b

theorem exact_19911bd236a0 : type_of% @Option.map₂_coe_coe := by
  intro α β γ f a b
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2Some certificate f a b

theorem exact_0928bf0beb6c : type_of% @Option.map₂_none_left := by
  intro α β γ f b
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2NoneLeft certificate f b

theorem exact_2ef1812875a8 : type_of% @Option.map₂_none_right := by
  intro α β γ f a
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2NoneRight certificate f a

theorem exact_917591a6ec54 : type_of% @Option.map₂_coe_left := by
  intro α β γ f a b
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2CoeLeft certificate f a b

theorem exact_f6aed372976c : type_of% @Option.map₂_coe_right := by
  intro α β γ f a b
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2CoeRight certificate f a b

theorem exact_9474aa455ab9 : type_of% @Option.mem_map₂_iff := by
  intro α β γ f a b c
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2MemIff certificate f a b c

theorem exact_d5f551c73925 : type_of% @Option.map₂_eq_some_iff := by
  intro α β γ f a b c
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2SomeIff certificate f a b c

theorem exact_e7ac62f47a4f : type_of% @Option.map₂_eq_none_iff := by
  intro α β γ f a b
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2NoneIff certificate f a b

theorem exact_afb29cd762f6 : type_of% @Option.map₂_swap := by
  intro α β γ f a b
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2Swap certificate f a b

theorem exact_fb3db05e235a : type_of% @Option.map_map₂ := by
  intro α β γ δ a b f g
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.mapMap2 certificate f g a b

theorem exact_fb9326a90e6c : type_of% @Option.map₂_map_left := by
  intro α β γ δ a b f g
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2MapLeft certificate f g a b

theorem exact_2c0167eb12c0 : type_of% @Option.map₂_map_right := by
  intro α β γ δ a b f g
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2MapRight certificate f g a b

theorem exact_5e714c91e4f8 : type_of% @Option.map₂_curry := by
  intro α β γ f a b
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2Curry certificate f a b

theorem exact_caef6828240a : type_of% @Option.map_uncurry := by
  intro α β γ f x
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.mapUncurry certificate f x

theorem exact_f096b9cf0edf : type_of% @Option.map₂_assoc := by
  intro α β γ δ a b c ε ε' f g f' g' h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2Assoc certificate a b c h

theorem exact_d8173f1c1427 : type_of% @Option.map₂_comm := by
  intro α β γ f a b g h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2Comm certificate a b h

theorem exact_048ff2926bce : type_of% @Option.map₂_left_comm := by
  intro α β γ δ a b c δ' ε f g f' g' h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2LeftComm certificate a b c h

theorem exact_f7fe2d8c865a : type_of% @Option.map₂_right_comm := by
  intro α β γ δ a b c δ' ε f g f' g' h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.map2RightComm certificate a b c h

theorem exact_9b9125d1c439 : type_of% @Option.map_map₂_distrib := by
  intro α β γ δ f a b α' β' g f' g1 g2 h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.distrib certificate a b h

theorem exact_a0ddf4253f84 : type_of% @Option.map_map₂_distrib_left := by
  intro α β γ δ f a b α' g f' g' h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.distribLeft certificate a b h

theorem exact_90b91635a206 : type_of% @Option.map_map₂_distrib_right := by
  intro α β γ δ f a b β' g f' g' h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.distribRight certificate a b h

theorem exact_7e163c162d8a : type_of% @Option.map₂_map_left_comm := by
  intro α β γ δ a b α' f g f' g' h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.mapLeftComm certificate a b h

theorem exact_5769fd620665 : type_of% @Option.map_map₂_right_comm := by
  intro α β γ δ a b β' f g f' g' h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.mapRightComm certificate a b h

theorem exact_61d0df719024 : type_of% @Option.map_map₂_antidistrib := by
  intro α β γ δ f a b α' β' g f' g1 g2 h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.antiDistrib certificate a b h

theorem exact_f8c22bf2f649 : type_of% @Option.map_map₂_antidistrib_left := by
  intro α β γ δ f a b β' g f' g' h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.antiDistribLeft certificate a b h

theorem exact_68a29c715081 : type_of% @Option.map_map₂_antidistrib_right := by
  intro α β γ δ f a b α' g f' g' h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.antiDistribRight certificate a b h

theorem exact_62a81fc504ae : type_of% @Option.map₂_map_left_anticomm := by
  intro α β γ δ a b α' f g f' g' h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.mapLeftAntiComm certificate a b h

theorem exact_31383ff3a8d8 : type_of% @Option.map_map₂_right_anticomm := by
  intro α β γ δ a b β' f g f' g' h
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.mapRightAntiComm certificate a b h

theorem exact_1f5cf9de1984 : type_of% @Option.map₂_left_identity := by
  intro α β f a h o
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.leftIdentity certificate a h o

theorem exact_1a1c0d137c36 : type_of% @Option.map₂_right_identity := by
  intro α β f b h o
  have certificate := Replay.exportedNegative
  exact Peanlib.OptionNAryExact.rightIdentity certificate b h o
end Peanlib.FinFunctionExact
#print axioms Peanlib.FinFunctionExact.exact_964cb0e4ba88
#print axioms Peanlib.FinFunctionExact.exact_40382e00cc66
#print axioms Peanlib.FinFunctionExact.exact_19911bd236a0
#print axioms Peanlib.FinFunctionExact.exact_0928bf0beb6c
#print axioms Peanlib.FinFunctionExact.exact_2ef1812875a8
#print axioms Peanlib.FinFunctionExact.exact_917591a6ec54
#print axioms Peanlib.FinFunctionExact.exact_f6aed372976c
#print axioms Peanlib.FinFunctionExact.exact_9474aa455ab9
#print axioms Peanlib.FinFunctionExact.exact_d5f551c73925
#print axioms Peanlib.FinFunctionExact.exact_e7ac62f47a4f
#print axioms Peanlib.FinFunctionExact.exact_afb29cd762f6
#print axioms Peanlib.FinFunctionExact.exact_fb3db05e235a
#print axioms Peanlib.FinFunctionExact.exact_fb9326a90e6c
#print axioms Peanlib.FinFunctionExact.exact_2c0167eb12c0
#print axioms Peanlib.FinFunctionExact.exact_5e714c91e4f8
#print axioms Peanlib.FinFunctionExact.exact_caef6828240a
#print axioms Peanlib.FinFunctionExact.exact_f096b9cf0edf
#print axioms Peanlib.FinFunctionExact.exact_d8173f1c1427
#print axioms Peanlib.FinFunctionExact.exact_048ff2926bce
#print axioms Peanlib.FinFunctionExact.exact_f7fe2d8c865a
#print axioms Peanlib.FinFunctionExact.exact_9b9125d1c439
#print axioms Peanlib.FinFunctionExact.exact_a0ddf4253f84
#print axioms Peanlib.FinFunctionExact.exact_90b91635a206
#print axioms Peanlib.FinFunctionExact.exact_7e163c162d8a
#print axioms Peanlib.FinFunctionExact.exact_5769fd620665
#print axioms Peanlib.FinFunctionExact.exact_61d0df719024
#print axioms Peanlib.FinFunctionExact.exact_f8c22bf2f649
#print axioms Peanlib.FinFunctionExact.exact_68a29c715081
#print axioms Peanlib.FinFunctionExact.exact_62a81fc504ae
#print axioms Peanlib.FinFunctionExact.exact_31383ff3a8d8
#print axioms Peanlib.FinFunctionExact.exact_1f5cf9de1984
#print axioms Peanlib.FinFunctionExact.exact_1a1c0d137c36
